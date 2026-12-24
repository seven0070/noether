package vade

import (
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"sync"
	"time"
)

// FailureMemory persists refuted conjectures and verified counterexamples so
// VADE never repeats an already-disproved hypothesis.
type FailureMemory struct {
	mu              sync.Mutex
	path            string
	Counterexamples []Counterexample `json:"counterexamples"`
}

// OpenFailureMemory loads or initializes a failure memory store at path.
func OpenFailureMemory(path string) (*FailureMemory, error) {
	if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
		return nil, fmt.Errorf("vade: mkdir memory dir: %w", err)
	}
	m := &FailureMemory{path: path}
	data, err := os.ReadFile(path)
	if os.IsNotExist(err) {
		return m, nil
	}
	if err != nil {
		return nil, fmt.Errorf("vade: read memory: %w", err)
	}
	if len(data) > 0 {
		if err := json.Unmarshal(data, m); err != nil {
			return nil, fmt.Errorf("vade: parse memory: %w", err)
		}
	}
	return m, nil
}

// Record adds a concrete counterexample (deduplicated) and flushes to disk.
func (m *FailureMemory) Record(cx Counterexample) error {
	m.mu.Lock()
	defer m.mu.Unlock()

	if cx.RecordedAt == "" {
		cx.RecordedAt = time.Now().UTC().Format(time.RFC3339)
	}
	for _, existing := range m.Counterexamples {
		if existing.Family == cx.Family && existing.Shift == cx.Shift &&
			existing.FormulaDesc == cx.FormulaDesc && existing.Actual == cx.Actual {
			return nil
		}
	}
	m.Counterexamples = append(m.Counterexamples, cx)
	return m.saveLocked()
}

// ContradictedBy checks whether any verified ground-truth point recorded in
// FailureMemory refutes conj (i.e. Shift >= conj.MinShift and conj.Predict(Shift) != Actual).
func (m *FailureMemory) ContradictedBy(conj Conjecture) *Counterexample {
	if m == nil {
		return nil
	}
	m.mu.Lock()
	defer m.mu.Unlock()

	for i := range m.Counterexamples {
		cx := m.Counterexamples[i]
		if cx.Family != conj.Family || cx.Actual <= 0 {
			continue
		}
		if cx.Shift >= conj.MinShift && conj.Predict(cx.Shift) != cx.Actual {
			cp := cx
			return &cp
		}
	}
	return nil
}

// All returns a snapshot of all recorded counterexamples.
func (m *FailureMemory) All() []Counterexample {
	m.mu.Lock()
	defer m.mu.Unlock()
	out := make([]Counterexample, len(m.Counterexamples))
	copy(out, m.Counterexamples)
	return out
}

func (m *FailureMemory) saveLocked() error {
	if m.path == "" {
		return nil
	}
	data, err := json.MarshalIndent(m, "", "  ")
	if err != nil {
		return err
	}
	return os.WriteFile(m.path, append(data, '\n'), 0o644)
}
