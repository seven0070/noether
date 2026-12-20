package par

import (
	"fmt"
	"math"
	"runtime"
	"sync"
)

// MaxWorkers is the hard upper bound on parallel worker goroutines.
const MaxWorkers = 64

// maxRangeLen caps par.Range slice allocation to avoid OOM/makeslice panics.
const maxRangeLen = 10_000_000

// ErrCodeRuntimeDomain is the diagnostic code prefix returned for invalid inputs.
const ErrCodeRuntimeDomain = "E_RUNTIME_DOMAIN"

// Config configures bounded deterministic parallel execution.
type Config struct {
	Workers int
}

// DomainError reports an invalid argument or domain violation in par operations.
type DomainError struct {
	Code    string
	Message string
}

func (e *DomainError) Error() string {
	return e.Code + ": " + e.Message
}

func domainErr(format string, args ...any) error {
	return &DomainError{
		Code:    ErrCodeRuntimeDomain,
		Message: fmt.Sprintf(format, args...),
	}
}

// ResolveWorkers resolves requested worker count into [1, min(GOMAXPROCS(0), MaxWorkers)].
// A requested value of 0 selects the default maximum. Negative values return E_RUNTIME_DOMAIN.
func ResolveWorkers(requested int) (int, error) {
	if requested < 0 {
		return 0, domainErr("workers must be non-negative, got %d", requested)
	}
	maxW := runtime.GOMAXPROCS(0)
	if maxW < 1 {
		maxW = 1
	}
	if maxW > MaxWorkers {
		maxW = MaxWorkers
	}
	if requested == 0 || requested > maxW {
		return maxW, nil
	}
	return requested, nil
}

type chunk struct {
	start int
	end   int
}

func partitionChunks(n, workers int) []chunk {
	if workers > n {
		workers = n
	}
	if workers <= 0 {
		return nil
	}
	base := n / workers
	rem := n % workers
	chunks := make([]chunk, workers)
	offset := 0
	for c := 0; c < workers; c++ {
		sz := base
		if c < rem {
			sz++
		}
		chunks[c] = chunk{start: offset, end: offset + sz}
		offset += sz
	}
	return chunks
}

func firstChunkErr(chunkErrs []error) error {
	for _, err := range chunkErrs {
		if err != nil {
			return err
		}
	}
	return nil
}

// Map applies fn to items[i] deterministically across a bounded worker pool.
// Results are returned in ascending index order. If multiple calls fail, the
// error from the lowest failing index is returned.
func Map[T any, U any](items []T, cfg Config, fn func(idx int, item T) (U, error)) ([]U, error) {
	workers, err := ResolveWorkers(cfg.Workers)
	if err != nil {
		return nil, err
	}
	if fn == nil {
		return nil, domainErr("Map callback must not be nil")
	}

	n := len(items)
	out := make([]U, n)
	if n == 0 {
		return out, nil
	}

	if workers == 1 || n < 2*workers {
		for i, it := range items {
			v, err := fn(i, it)
			if err != nil {
				return nil, err
			}
			out[i] = v
		}
		return out, nil
	}

	chunks := partitionChunks(n, workers)
	chunkErrs := make([]error, len(chunks))
	var wg sync.WaitGroup
	wg.Add(len(chunks))
	for c, ch := range chunks {
		go func(cid int, ch chunk) {
			defer wg.Done()
			for i := ch.start; i < ch.end; i++ {
				v, err := fn(i, items[i])
				if err != nil {
					chunkErrs[cid] = err
					return
				}
				out[i] = v
			}
		}(c, ch)
	}
	wg.Wait()

	if err := firstChunkErr(chunkErrs); err != nil {
		return nil, err
	}
	return out, nil
}

// Filter keeps items[i] for which fn(i, items[i]) returns true, preserving
// ascending index order. If multiple calls fail, the lowest failing index error wins.
func Filter[T any](items []T, cfg Config, fn func(idx int, item T) (bool, error)) ([]T, error) {
	workers, err := ResolveWorkers(cfg.Workers)
	if err != nil {
		return nil, err
	}
	if fn == nil {
		return nil, domainErr("Filter callback must not be nil")
	}

	n := len(items)
	if n == 0 {
		return []T{}, nil
	}

	if workers == 1 || n < 2*workers {
		out := make([]T, 0, n)
		for i, it := range items {
			keep, err := fn(i, it)
			if err != nil {
				return nil, err
			}
			if keep {
				out = append(out, it)
			}
		}
		return out, nil
	}

	keep := make([]bool, n)
	chunks := partitionChunks(n, workers)
	chunkErrs := make([]error, len(chunks))
	var wg sync.WaitGroup
	wg.Add(len(chunks))
	for c, ch := range chunks {
		go func(cid int, ch chunk) {
			defer wg.Done()
			for i := ch.start; i < ch.end; i++ {
				ok, err := fn(i, items[i])
				if err != nil {
					chunkErrs[cid] = err
					return
				}
				keep[i] = ok
			}
		}(c, ch)
	}
	wg.Wait()

	if err := firstChunkErr(chunkErrs); err != nil {
		return nil, err
	}
	out := make([]T, 0, n)
	for i, k := range keep {
		if k {
			out = append(out, items[i])
		}
	}
	return out, nil
}

// reduceBalanced reduces a non-empty slice using a balanced binary tree.
func reduceBalanced[U any](vals []U, combine func(U, U) (U, error)) (U, error) {
	if len(vals) == 1 {
		return vals[0], nil
	}
	cur := vals
	for len(cur) > 1 {
		nextLen := (len(cur) + 1) / 2
		next := make([]U, 0, nextLen)
		for i := 0; i < len(cur); i += 2 {
			if i+1 < len(cur) {
				merged, err := combine(cur[i], cur[i+1])
				if err != nil {
					var zero U
					return zero, err
				}
				next = append(next, merged)
			} else {
				next = append(next, cur[i])
			}
		}
		cur = next
	}
	return cur[0], nil
}

// Reduce maps items[i] with mapFn in parallel chunks, reduces all mapped results
// via a balanced binary tree with combine (independent of worker count), and
// left-folds the result onto init: combine(init, root). On map errors, the
// lowest failing index error wins.
func Reduce[T any, U any](
	items []T,
	init U,
	cfg Config,
	mapFn func(idx int, item T) (U, error),
	combine func(U, U) (U, error),
) (U, error) {
	var zero U
	workers, err := ResolveWorkers(cfg.Workers)
	if err != nil {
		return zero, err
	}
	if mapFn == nil {
		return zero, domainErr("Reduce mapFn must not be nil")
	}
	if combine == nil {
		return zero, domainErr("Reduce combine must not be nil")
	}

	n := len(items)
	if n == 0 {
		return init, nil
	}

	vals := make([]U, n)
	if workers == 1 || n < 2*workers {
		for i, it := range items {
			v, err := mapFn(i, it)
			if err != nil {
				return zero, err
			}
			vals[i] = v
		}
	} else {
		chunks := partitionChunks(n, workers)
		chunkErrs := make([]error, len(chunks))
		var wg sync.WaitGroup
		wg.Add(len(chunks))
		for c, ch := range chunks {
			go func(cid int, ch chunk) {
				defer wg.Done()
				for i := ch.start; i < ch.end; i++ {
					v, err := mapFn(i, items[i])
					if err != nil {
						chunkErrs[cid] = err
						return
					}
					vals[i] = v
				}
			}(c, ch)
		}
		wg.Wait()

		if err := firstChunkErr(chunkErrs); err != nil {
			return zero, err
		}
	}

	root, err := reduceBalanced(vals, combine)
	if err != nil {
		return zero, err
	}
	return combine(init, root)
}

// Range applies fn to each integer in the half-open interval [lo, hi) across a
// bounded worker pool. Results are returned in ascending order. If multiple
// calls fail, the lowest failing index error wins.
func Range[U any](lo, hi int, cfg Config, fn func(i int) (U, error)) ([]U, error) {
	workers, err := ResolveWorkers(cfg.Workers)
	if err != nil {
		return nil, err
	}
	if fn == nil {
		return nil, domainErr("Range callback must not be nil")
	}
	if hi <= lo {
		return []U{}, nil
	}
	// Overflow-safe length calculation using uint64 subtraction.
	length := uint64(int64(hi)) - uint64(int64(lo))
	if length > uint64(math.MaxInt) {
		return nil, domainErr("range [%d, %d) length overflows int", lo, hi)
	}
	if length > maxRangeLen {
		return nil, domainErr("range [%d, %d) length %d exceeds maximum %d", lo, hi, length, maxRangeLen)
	}
	n := int(length)
	out := make([]U, n)

	if workers == 1 || n < 2*workers {
		for idx := 0; idx < n; idx++ {
			v, err := fn(lo + idx)
			if err != nil {
				return nil, err
			}
			out[idx] = v
		}
		return out, nil
	}

	chunks := partitionChunks(n, workers)
	chunkErrs := make([]error, len(chunks))
	var wg sync.WaitGroup
	wg.Add(len(chunks))
	for c, ch := range chunks {
		go func(cid int, ch chunk) {
			defer wg.Done()
			for idx := ch.start; idx < ch.end; idx++ {
				v, err := fn(lo + idx)
				if err != nil {
					chunkErrs[cid] = err
					return
				}
				out[idx] = v
			}
		}(c, ch)
	}
	wg.Wait()

	if err := firstChunkErr(chunkErrs); err != nil {
		return nil, err
	}
	return out, nil
}
