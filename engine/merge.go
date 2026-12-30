package kv

import (
	"context"
	"errors"
	"fmt"
	"runtime"
	"sort"
	"time"
)

type pacer struct {
	ctx  context.Context
	stop <-chan struct{}
	rate int64
}

func (p *pacer) check() error {
	select {
	case <-p.stop:
		return ErrClosed
	case <-p.ctx.Done():
		return p.ctx.Err()
	default:
		return nil
	}
}
func (p *pacer) wait(n int) error {
	if err := p.check(); err != nil {
		return err
	}
	runtime.Gosched()
	if p.rate == 0 {
		return nil
	}
	delay := time.Duration(int64(n) * int64(time.Second) / p.rate)
	if delay <= 0 {
		return nil
	}
	timer := time.NewTimer(delay)
	defer timer.Stop()
	select {
	case <-timer.C:
		return nil
	case <-p.stop:
		return ErrClosed
	case <-p.ctx.Done():
		return p.ctx.Err()
	}
}
func (d *DB) acquire(ctx context.Context) error {
	if ctx == nil {
		return ErrInvalid
	}
	select {
	case d.maintenance <- struct{}{}:
		return nil
	case <-d.stop:
		return ErrClosed
	case <-ctx.Done():
		return ctx.Err()
	}
}
func (d *DB) release() { <-d.maintenance }

func (d *DB) Merge(ids []uint64) error { return d.MergeContext(context.Background(), ids) }

// MergeContext accepts arbitrary distinct live run IDs. Cancellation before
// manifest publication leaves the input runs intact. Publication is indivisible
// from the caller's perspective and is not interrupted midway by cancellation.
func (d *DB) MergeContext(ctx context.Context, ids []uint64) error {
	if err := d.acquire(ctx); err != nil {
		return err
	}
	defer d.release()
	return d.merge(ctx, ids)
}

func (d *DB) merge(ctx context.Context, ids []uint64) error {
	if len(ids) < 2 || len(ids) > d.opts.MaxMergeRuns {
		return fmt.Errorf("%w: merge fan-in", ErrInvalid)
	}
	selected := make(map[uint64]bool, len(ids))
	for _, id := range ids {
		if id == 0 || selected[id] {
			return fmt.Errorf("%w: duplicate or zero run", ErrInvalid)
		}
		selected[id] = true
	}
	pace := &pacer{ctx, d.stop, d.opts.MergeBytesPerSecond}
	if err := pace.check(); err != nil {
		return err
	}
	d.mu.Lock()
	if err := d.status(); err != nil {
		d.mu.Unlock()
		return err
	}
	inputs := make([]*run, 0, len(ids))
	var inputRows uint64
	for _, r := range d.runs {
		if selected[r.ID] {
			inputs = append(inputs, r)
			inputRows += r.Records
		}
	}
	if len(inputs) != len(ids) {
		d.mu.Unlock()
		return ErrStale
	}
	// Only Flush may add a new run while this merge holds maintenance.
	// Its records are all newer than the selected on-disk inputs.
	drop := len(inputs) == len(d.runs) && d.opts.DropTombstonesOnFullMerge
	id, err := d.reserve()
	d.mu.Unlock()
	if err != nil {
		return err
	}
	d.c.merging.Store(true)
	defer d.c.merging.Store(false)
	defer d.c.mergeTemp.Store(0)
	now := d.opts.Clock().UnixNano()
	b, err := d.newBuilder(id, d.c.ticks.Load(), pace)
	if err != nil {
		return err
	}
	b.initFilter(inputRows)
	streams := make([]*iterator, 0, len(inputs))
	for _, r := range inputs {
		it, err := diskIterator(sourceIO{d, mergeIO, pace}, r, nil, nil)
		if err != nil {
			b.discard()
			return err
		}
		streams = append(streams, it)
	}
	var seen, dropped, shadowed, skippedBytes uint64
	err = walk(streams, func(r record) (bool, error) {
		if err := pace.check(); err != nil {
			return false, err
		}
		seen++
		if d.opts.SkipShadowed && d.obsolete(r, selected) {
			shadowed++
			skippedBytes += uint64(len(r.key) + len(r.val))
			return true, nil
		}
		if r.invisible(now) {
			if drop {
				dropped++
				return true, nil
			}
			r.dead = true
			r.expires = 0
			r.val = nil
		}
		return true, b.add(r)
	})
	if err != nil {
		b.discard()
		return err
	}
	output, err := b.finish()
	if err != nil {
		b.discard()
		return err
	}
	d.mu.Lock()
	defer d.mu.Unlock()
	err = pace.check()
	if err == nil {
		err = d.status()
	}
	if err != nil {
		if output != nil {
			output.close()
		}
		b.discard()
		return err
	}
	next := make([]*run, 0, len(d.runs)-len(inputs)+1)
	for _, r := range d.runs {
		if !selected[r.ID] {
			next = append(next, r)
		}
	}
	if output != nil {
		next = append(next, output)
	}
	sort.Slice(next, func(i, j int) bool { return next[i].ID < next[j].ID })
	if err = d.publish(next, d.durableSeq); err != nil {
		if output != nil {
			output.close()
		}
		return d.fatal(err)
	}
	d.hook("before-retire")
	for _, r := range inputs {
		d.heads.forget(r)
		d.retireRun(r)
	}
	d.churn.merged(selected)
	d.c.shadowedRows.Add(shadowed)
	d.c.shadowedBytes.Add(skippedBytes)
	d.c.discarded.Add(inputRows - seen + shadowed)
	d.c.dropped.Add(dropped)
	d.c.merges.Add(1)
	if schedule, ok := d.opts.Policy.(interface {
		applied(map[uint64]bool, RunInfo)
	}); ok {
		var meta RunInfo
		if output != nil {
			meta = output.RunInfo
		}
		schedule.applied(selected, meta)
		if d.opts.Background {
			select {
			case d.notify <- struct{}{}:
			default:
			}
		}
	}
	return nil
}

// Relief is independent of the optional policy. It bounds the number of open
// runs when a writer would otherwise exceed the configured limit.
func (d *DB) relieve() error {
	ctx := context.Background()
	if err := d.acquire(ctx); err != nil {
		return err
	}
	defer d.release()
	s := d.Snapshot()
	if len(s.Runs) < d.opts.MaxRuns {
		return nil
	}
	sort.SliceStable(s.Runs, func(i, j int) bool { return s.Runs[i].Bytes() < s.Runs[j].Bytes() })
	if err := d.merge(ctx, []uint64{s.Runs[0].ID, s.Runs[1].ID}); err != nil {
		return err
	}
	d.c.forcedMerges.Add(1)
	return nil
}

// CompactOnce consumes accumulated scheduling capacity and evaluates Policy
// on a private snapshot. The policy must return promptly and must not reenter
// this DB. Use MergeContext for explicit control independent of the policy.
func (d *DB) CompactOnce(ctx context.Context) (bool, error) {
	if err := d.acquire(ctx); err != nil {
		return false, err
	}
	defer d.release()
	if err := ctx.Err(); err != nil {
		return false, err
	}
	d.mu.Lock()
	if err := d.status(); err != nil {
		d.mu.Unlock()
		return false, err
	}
	s := d.snapshot()
	d.churn.filter(&s)
	d.c.capacity.Store(0)
	d.mu.Unlock()
	if d.opts.Policy == nil {
		return false, nil
	}
	ids := d.opts.Policy.Pick(s)
	if len(ids) == 0 {
		return false, nil
	}
	err := d.merge(ctx, ids)
	return err == nil, err
}

func (d *DB) work() {
	defer d.worker.Done()
	for {
		select {
		case <-d.stop:
			return
		case <-d.notify:
			_, err := d.CompactOnce(context.Background())
			if errors.Is(err, ErrClosed) {
				return
			}
			if err != nil {
				d.mu.Lock()
				d.backgroundErr = err
				d.mu.Unlock()
				// Avoid retrying an invalid policy or a space error on every query.
				return
			}
		}
	}
}
