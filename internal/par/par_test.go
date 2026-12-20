package par

import (
	"errors"
	"fmt"
	"runtime"
	"strings"
	"sync/atomic"
	"testing"
)

func TestResolveWorkers(t *testing.T) {
	maxExpected := runtime.GOMAXPROCS(0)
	if maxExpected > MaxWorkers {
		maxExpected = MaxWorkers
	}
	if maxExpected < 1 {
		maxExpected = 1
	}

	w, err := ResolveWorkers(0)
	if err != nil || w != maxExpected {
		t.Fatalf("ResolveWorkers(0) = (%d, %v), want (%d, nil)", w, err, maxExpected)
	}
	w, err = ResolveWorkers(1)
	if err != nil || w != 1 {
		t.Fatalf("ResolveWorkers(1) = (%d, %v), want (1, nil)", w, err)
	}
	w, err = ResolveWorkers(9999)
	if err != nil || w != maxExpected {
		t.Fatalf("ResolveWorkers(9999) = (%d, %v), want (%d, nil)", w, err, maxExpected)
	}
	_, err = ResolveWorkers(-1)
	if err == nil || !strings.Contains(err.Error(), "E_RUNTIME_DOMAIN") {
		t.Fatalf("ResolveWorkers(-1) err = %v, want E_RUNTIME_DOMAIN", err)
	}
}

func TestMapOrderAndSequentialFastPath(t *testing.T) {
	items := make([]int, 100)
	for i := range items {
		items[i] = i
	}
	for _, workers := range []int{0, 1, 2, 4, 8} {
		out, err := Map(items, Config{Workers: workers}, func(idx, item int) (int, error) {
			if idx != item {
				return 0, fmt.Errorf("index mismatch: %d != %d", idx, item)
			}
			return item * item, nil
		})
		if err != nil {
			t.Fatalf("workers=%d unexpected error: %v", workers, err)
		}
		if len(out) != len(items) {
			t.Fatalf("workers=%d len=%d, want %d", workers, len(out), len(items))
		}
		for i, v := range out {
			if v != i*i {
				t.Fatalf("workers=%d out[%d]=%d, want %d", workers, i, v, i*i)
			}
		}
	}

	// Sequential fast-path when len < 2*workers.
	small := []int{1, 2, 3, 4}
	out, err := Map(small, Config{Workers: 4}, func(idx, item int) (int, error) {
		return item + 10, nil
	})
	if err != nil || len(out) != 4 || out[3] != 14 {
		t.Fatalf("small Map = (%v, %v)", out, err)
	}

	// Empty slice.
	empty, err := Map([]int{}, Config{Workers: 4}, func(idx, item int) (int, error) {
		return item, nil
	})
	if err != nil || len(empty) != 0 {
		t.Fatalf("empty Map = (%v, %v)", empty, err)
	}

	// Nil callback.
	if _, err := Map[int, int](small, Config{Workers: 2}, nil); err == nil || !strings.Contains(err.Error(), "E_RUNTIME_DOMAIN") {
		t.Fatalf("nil fn err = %v, want E_RUNTIME_DOMAIN", err)
	}
}

func TestMapLowestFailingIndexWins(t *testing.T) {
	items := make([]int, 200)
	for i := range items {
		items[i] = i
	}
	for trial := 0; trial < 20; trial++ {
		_, err := Map(items, Config{Workers: 8}, func(idx, item int) (int, error) {
			if idx == 17 || idx == 53 || idx == 129 || idx == 180 {
				return 0, fmt.Errorf("fail at %d", idx)
			}
			return item, nil
		})
		if err == nil || err.Error() != "fail at 17" {
			t.Fatalf("trial %d: got err %v, want \"fail at 17\"", trial, err)
		}
	}
}

func TestFilterOrderAndErrors(t *testing.T) {
	items := make([]int, 150)
	for i := range items {
		items[i] = i
	}
	for _, workers := range []int{1, 2, 4, 8} {
		out, err := Filter(items, Config{Workers: workers}, func(idx, item int) (bool, error) {
			return item%3 == 0, nil
		})
		if err != nil {
			t.Fatalf("workers=%d unexpected error: %v", workers, err)
		}
		if len(out) != 50 {
			t.Fatalf("workers=%d len=%d, want 50", workers, len(out))
		}
		for i, v := range out {
			if v != i*3 {
				t.Fatalf("workers=%d out[%d]=%d, want %d", workers, i, v, i*3)
			}
		}
	}

	_, err := Filter(items, Config{Workers: 8}, func(idx, item int) (bool, error) {
		if idx == 12 || idx == 99 {
			return false, fmt.Errorf("filter fail %d", idx)
		}
		return true, nil
	})
	if err == nil || err.Error() != "filter fail 12" {
		t.Fatalf("Filter err = %v, want \"filter fail 12\"", err)
	}
}

func TestReduceTreeAndInit(t *testing.T) {
	items := make([]int, 128)
	wantSum := 1000
	for i := range items {
		items[i] = i + 1
		wantSum += i + 1
	}

	for _, workers := range []int{1, 2, 4, 8} {
		got, err := Reduce(items, 1000, Config{Workers: workers},
			func(idx, item int) (int, error) { return item, nil },
			func(a, b int) (int, error) { return a + b, nil },
		)
		if err != nil || got != wantSum {
			t.Fatalf("workers=%d Reduce sum = (%d, %v), want (%d, nil)", workers, got, err, wantSum)
		}
	}

	// Verify balanced binary tree structure over chunks followed by left-fold with init.
	letters := []string{"a", "b", "c", "d", "e", "f", "g", "h"}
	treeStr, err := Reduce(letters, "INIT", Config{Workers: 4},
		func(idx int, s string) (string, error) { return s, nil },
		func(a, b string) (string, error) { return "(" + a + "+" + b + ")", nil },
	)
	if err != nil {
		t.Fatalf("Reduce tree error: %v", err)
	}
	wantTree := "(INIT+(((a+b)+(c+d))+((e+f)+(g+h))))"
	if treeStr != wantTree {
		t.Fatalf("Reduce tree = %s, want %s", treeStr, wantTree)
	}

	// Empty returns init.
	gotEmpty, err := Reduce([]int{}, 42, Config{Workers: 4},
		func(idx, item int) (int, error) { return item, nil },
		func(a, b int) (int, error) { return a + b, nil },
	)
	if err != nil || gotEmpty != 42 {
		t.Fatalf("empty Reduce = (%d, %v), want (42, nil)", gotEmpty, err)
	}

	// Lowest failing index wins.
	_, err = Reduce(items, 0, Config{Workers: 8},
		func(idx, item int) (int, error) {
			if idx == 11 || idx == 77 || idx == 120 {
				return 0, fmt.Errorf("reduce fail %d", idx)
			}
			return item, nil
		},
		func(a, b int) (int, error) { return a + b, nil },
	)
	if err == nil || err.Error() != "reduce fail 11" {
		t.Fatalf("Reduce err = %v, want \"reduce fail 11\"", err)
	}
}

func TestRangeOrderRaceAndErrors(t *testing.T) {
	var calls atomic.Int64
	out, err := Range(-50, 150, Config{Workers: 8}, func(i int) (int, error) {
		calls.Add(1)
		return i * 2, nil
	})
	if err != nil {
		t.Fatalf("Range unexpected err: %v", err)
	}
	if len(out) != 200 || calls.Load() != 200 {
		t.Fatalf("Range len=%d calls=%d, want 200", len(out), calls.Load())
	}
	for idx, v := range out {
		want := (-50 + idx) * 2
		if v != want {
			t.Fatalf("out[%d]=%d, want %d", idx, v, want)
		}
	}

	// Empty / reversed range.
	empty, err := Range(10, 10, Config{Workers: 4}, func(i int) (int, error) { return i, nil })
	if err != nil || len(empty) != 0 {
		t.Fatalf("Range(10,10) = (%v, %v)", empty, err)
	}
	rev, err := Range(10, 5, Config{Workers: 4}, func(i int) (int, error) { return i, nil })
	if err != nil || len(rev) != 0 {
		t.Fatalf("Range(10,5) = (%v, %v)", rev, err)
	}

	// Lowest failing index error wins.
	sentinel := errors.New("boom-30")
	_, err = Range(10, 200, Config{Workers: 8}, func(i int) (int, error) {
		if i == 30 {
			return 0, sentinel
		}
		if i == 150 {
			return 0, errors.New("boom-150")
		}
		return i, nil
	})
	if !errors.Is(err, sentinel) {
		t.Fatalf("Range err = %v, want sentinel boom-30", err)
	}
}
