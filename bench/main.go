package main

import (
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"os"
)

func emit(path string, v any) error {
	p, err := json.MarshalIndent(v, "", "  ")
	if err != nil {
		return err
	}
	p = append(p, '\n')
	if path == "" {
		_, err = os.Stdout.Write(p)
		return err
	}
	f, err := os.OpenFile(path, os.O_CREATE|os.O_EXCL|os.O_WRONLY, 0600)
	if err != nil {
		return err
	}
	_, werr := f.Write(p)
	return errors.Join(werr, f.Close())
}

func command(args []string) error {
	if len(args) < 1 {
		return errors.New("use generate, run, compare, or settle")
	}
	flags := flag.NewFlagSet(args[0], flag.ContinueOnError)
	switch args[0] {
	case "settle":
		return settleCommand(args[1:])
	case "generate":
		g := Generator{}
		flags.StringVar(&g.Path, "trace", "", "new JSONL trace path")
		flags.StringVar(&g.Profile, "profile", "mixed", "mixed, read, write, hot, phases, overwrite, scan, refresh, rotating, shifting")
		flags.IntVar(&g.Keys, "keys", 1024, "prefill key count")
		flags.IntVar(&g.Ops, "ops", 2000, "operations after prefill")
		flags.IntVar(&g.Batch, "batch", 16, "write batch size")
		flags.IntVar(&g.ValueBytes, "value", 128, "value size in bytes")
		flags.IntVar(&g.Limit, "limit", 32, "range and prefix limit")
		flags.Int64Var(&g.Seed, "seed", 20261230, "pseudorandom seed")
		if err := flags.Parse(args[1:]); err != nil {
			return err
		}
		if flags.NArg() != 0 {
			return errors.New("unexpected argument")
		}
		return g.generate()
	case "run":
		c := Config{}
		flags.IntVar(&c.WorkingSetMiB, "ws-mib", 0, "enforced Windows process working-set maximum, MiB (0: unchanged)")
		flags.IntVar(&c.SampleEvery, "sample-every", 0, "emit cumulative process and operation timing samples every N wire operations")
		flags.StringVar(&c.Engine, "engine", "", "oracle, mskv, pebble or an optional native engine")
		flags.IntVar(&c.MapMiB, "map-mib", 512, "LMDB address space in MiB")
		flags.StringVar(&c.Path, "db", "", "new or empty database directory")
		flags.StringVar(&c.Policy, "policy", "adaptive", "mskv policy name")
		flags.IntVar(&c.MemBytes, "mem", 4<<20, "nominal aggregate write buffer budget")
		flags.IntVar(&c.CacheBytes, "cache", 8<<20, "block cache budget in bytes")
		flags.IntVar(&c.BlockBytes, "block", 32<<10, "block size target")
		flags.IntVar(&c.MaxRuns, "max-runs", 32, "mskv maximum runs")
		flags.IntVar(&c.FanIn, "fan-in", 8, "mskv maximum merge width")
		flags.Uint64Var(&c.UnitBytes, "unit", 32<<10, "mskv comparison bytes per model unit")
		flags.Int64Var(&c.TempBytes, "temp", 1<<30, "mskv compaction output bound")
		flags.Int64Var(&c.MergeRate, "merge-rate", 0, "mskv paced streaming bytes/s, 0 unpaced")
		flags.Int64Var(&c.WALBytes, "wal", 0, "mskv maximum WAL size in bytes, 0 means twice -mem")
		trace := flags.String("trace", "", "input JSONL file")
		out := flags.String("out", "", "new report path or stdout")
		if err := flags.Parse(args[1:]); err != nil {
			return err
		}
		if flags.NArg() != 0 || *trace == "" {
			return errors.New("expected -trace and recognized flags")
		}
		if *out != "" {
			if _, err := os.Stat(*out); !errors.Is(err, os.ErrNotExist) {
				return fmt.Errorf("report file already exists or is inaccessible: %s", *out)
			}
		}
		result, err := run(c, *trace)
		if err != nil {
			return err
		}
		return emit(*out, result)
	case "compare":
		out := flags.String("out", "", "new report path or stdout")
		if err := flags.Parse(args[1:]); err != nil {
			return err
		}
		result, err := compare(flags.Args())
		if err != nil {
			return err
		}
		return emit(*out, result)
	}
	return errors.New("unknown subcommand")
}
func main() {
	if err := command(os.Args[1:]); err != nil {
		if !errors.Is(err, flag.ErrHelp) {
			fmt.Fprintln(os.Stderr, err)
			os.Exit(1)
		}
	}
}
