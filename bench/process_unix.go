//go:build linux || darwin || freebsd || openbsd || netbsd

package main

import (
	"errors"
	"runtime"
	"syscall"
	"time"
)

func workingSetLimit(capBytes uint64) error {
	return errors.New("this replay uses a Windows working-set limit; omit -ws-mib on other systems")
}

var zero = time.Now()

const frequency = uint64(1_000_000_000)
const clockName = "time.Since(monotonic)"

func clockNow() uint64 { return uint64(time.Since(zero).Nanoseconds()) }

func sampleProcess() proc {
	var p proc
	var u syscall.Rusage
	if syscall.Getrusage(syscall.RUSAGE_SELF, &u) == nil {
		cpu := uint64(u.Utime.Nano() + u.Stime.Nano())
		peak := uint64(u.Maxrss)
		if runtime.GOOS != "darwin" {
			peak *= 1024
		}
		p.cpu = &cpu
		p.rss = &peak
	}
	return p
}
