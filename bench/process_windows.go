//go:build windows

package main

import (
	"fmt"
	"syscall"
	"unsafe"
)

// Apply only to this isolated replay process. It does not cap the shared OS
// file cache, virtual address reservations or private committed pages.
func workingSetLimit(capBytes uint64) error {
	h, e := syscall.GetCurrentProcess()
	if e != nil {
		return e
	}
	var lo, hi uintptr
	var flags uint32
	get := kernel.NewProc("GetProcessWorkingSetSizeEx")
	query := func() error {
		ok, _, err := get.Call(uintptr(h), uintptr(unsafe.Pointer(&lo)), uintptr(unsafe.Pointer(&hi)), uintptr(unsafe.Pointer(&flags)))
		if ok == 0 {
			return err
		}
		return nil
	}
	if err := query(); err != nil {
		return err
	}
	if ok, _, err := kernel.NewProc("SetProcessWorkingSetSizeEx").Call(uintptr(h), lo, uintptr(capBytes), 4); ok == 0 {
		return err
	}
	if err := query(); err != nil {
		return err
	}
	if flags&4 == 0 || uint64(hi) != capBytes {
		return fmt.Errorf("unexpected hard working set %d, flags=%x", hi, flags)
	}
	return nil
}

var kernel = syscall.NewLazyDLL("kernel32.dll")
var ioCounters = kernel.NewProc("GetProcessIoCounters")
var memoryCounters = kernel.NewProc("K32GetProcessMemoryInfo")
var qpc = kernel.NewProc("QueryPerformanceCounter")
var frequency = func() uint64 {
	var hz uint64
	if ok, _, _ := kernel.NewProc("QueryPerformanceFrequency").Call(uintptr(unsafe.Pointer(&hz))); ok == 0 || hz == 0 || hz > 10_000_000_000 {
		panic("invalid performance counter frequency")
	}
	return hz
}()

const clockName = "QueryPerformanceCounter"

func clockNow() uint64 {
	var ticks uint64
	if ok, _, _ := qpc.Call(uintptr(unsafe.Pointer(&ticks))); ok == 0 {
		panic("QueryPerformanceCounter failed")
	}
	return ticks/frequency*1_000_000_000 + (ticks%frequency)*1_000_000_000/frequency
}

func sampleProcess() proc {
	var p proc
	h, e := syscall.GetCurrentProcess()
	if e != nil {
		return p
	}
	var create, exit, kernel, user syscall.Filetime
	if syscall.GetProcessTimes(h, &create, &exit, &kernel, &user) == nil {
		nanos := func(f syscall.Filetime) uint64 { return (uint64(f.HighDateTime)<<32 | uint64(f.LowDateTime)) * 100 }
		total := nanos(kernel) + nanos(user)
		p.cpu = &total
	}
	var counts [6]uint64
	if ioCounters.Find() == nil {
		if ok, _, _ := ioCounters.Call(uintptr(h), uintptr(unsafe.Pointer(&counts))); ok != 0 {
			p.reads = &counts[3]
			p.writes = &counts[4]
		}
	}
	var mem struct {
		size, faults uint32
		peak         uintptr
		other        [7]uintptr
	}
	mem.size = uint32(unsafe.Sizeof(mem))
	if memoryCounters.Find() == nil {
		if ok, _, _ := memoryCounters.Call(uintptr(h), uintptr(unsafe.Pointer(&mem)), uintptr(mem.size)); ok != 0 {
			rss := uint64(mem.peak)
			p.rss = &rss
		}
	}
	return p
}
