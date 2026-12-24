// Package narrate implements Noether's One-Way "Code Speaks" narration engine.
//
// Design principle:
//   - Input math stays 100% typed and exact (zero speech-to-text transcription bugs).
//   - Output events (program runs, kernel verdicts, SAT portfolio races, counterexamples,
//     Lean 4 infinite lifts, and ledger audits) are rendered into clear spoken scripts
//     in customizable personas (`simple`, `referee`, `researcher`).
//   - Any output voice backend (browser Web Speech API, local CLI TTS, or an external
//     NVIDIA PersonaPlex GPU adapter) can subscribe to the Hub's real-time stream.
package narrate

import (
	"encoding/json"
	"fmt"
	"os/exec"
	"runtime"
	"strings"
	"sync"
	"time"
)

// Persona selects the speaking tone of Noether's one-way narration.
type Persona string

const (
	PersonaSimple     Persona = "simple"
	PersonaReferee    Persona = "referee"
	PersonaResearcher Persona = "researcher"
)

// ParsePersona normalizes a persona string, returning an error if unknown.
func ParsePersona(raw string) (Persona, error) {
	switch strings.ToLower(strings.TrimSpace(raw)) {
	case "", "simple":
		return PersonaSimple, nil
	case "referee":
		return PersonaReferee, nil
	case "researcher":
		return PersonaResearcher, nil
	default:
		return "", fmt.Errorf("unknown narration persona %q (valid: simple, referee, researcher)", raw)
	}
}

// Event is a single structured narration item emitted by Noether / VADE / MCP.
type Event struct {
	Seq       int            `json:"seq"`
	Timestamp string         `json:"timestamp"`
	Kind      string         `json:"kind"`   // program_run | exact_value | conjecture_refuted | conjecture_mined | infinite_theorem | algebra_cert | ledger_audit | flashback | evolve_step | mcp_call
	Status    string         `json:"status"` // PROVED | REFUTED | BOUNDED | UNKNOWN | OK | ERROR
	Persona   Persona        `json:"persona"`
	Title     string         `json:"title"`
	Spoken    string         `json:"spoken"`
	Detail    string         `json:"detail,omitempty"`
	Meta      map[string]any `json:"meta,omitempty"`
}

// HumanizeMath converts compact math syntax into clean, speakable English phrases.
func HumanizeMath(expr string) string {
	s := strings.TrimSpace(expr)
	repl := []struct{ old, new string }{
		{"∀", "for all "},
		{">=", " is at least "},
		{"≥", " is at least "},
		{"<=", " is at most "},
		{"≤", " is at most "},
		{"==", " equals "},
		{"!=", " does not equal "},
		{"≠", " does not equal "},
		{"^4", " to the fourth"},
		{"^3", " cubed"},
		{"^2", " squared"},
		{"*", " times "},
		{" + ", " plus "},
		{" - ", " minus "},
		{" = ", " equals "},
	}
	for _, r := range repl {
		s = strings.ReplaceAll(s, r.old, r.new)
	}
	// Clean double spaces.
	return strings.Join(strings.Fields(s), " ")
}

// Render builds a persona-styled Event from a structured mathematical verdict.
func Render(persona Persona, kind, status, title, detail string, meta map[string]any) Event {
	if persona == "" {
		persona = PersonaSimple
	}
	spoken := formatSpoken(persona, kind, status, title, detail, meta)
	return Event{
		Timestamp: time.Now().UTC().Format(time.RFC3339),
		Kind:      kind,
		Status:    status,
		Persona:   persona,
		Title:     title,
		Spoken:    spoken,
		Detail:    detail,
		Meta:      meta,
	}
}

func strMeta(meta map[string]any, key string) string {
	if meta == nil {
		return ""
	}
	v, ok := meta[key]
	if !ok || v == nil {
		return ""
	}
	return fmt.Sprint(v)
}

func formatSpoken(persona Persona, kind, status, title, detail string, meta map[string]any) string {
	switch kind {
	case "program_run":
		file := strMeta(meta, "file")
		ob := strMeta(meta, "obligations")
		val := strMeta(meta, "value")
		switch persona {
		case PersonaReferee:
			if status == "ERROR" {
				return fmt.Sprintf("Program %s rejected: %s.", file, detail)
			}
			return fmt.Sprintf("Program %s passed typecheck and execution with %s obligations checked; final value %s.", file, ob, val)
		case PersonaResearcher:
			if status == "ERROR" {
				return fmt.Sprintf("Run failed on %s: %s.", file, detail)
			}
			return fmt.Sprintf("Executed %s: status %s, %s obligations, result %s.", file, status, ob, val)
		default:
			if status == "ERROR" {
				return fmt.Sprintf("Noether stopped on %s because of an error: %s.", file, detail)
			}
			return fmt.Sprintf("Noether finished %s cleanly with result %s and checked %s proof obligations.", file, val, ob)
		}

	case "exact_value":
		fam := strMeta(meta, "family")
		shift := strMeta(meta, "shift")
		val := strMeta(meta, "exact")
		solver := strMeta(meta, "solver")
		switch persona {
		case PersonaReferee:
			return fmt.Sprintf("Certified finite bound for %s at shift %s: exact threshold %s, verified by frozen DRAT checker and cross-check.", fam, shift, val)
		case PersonaResearcher:
			return fmt.Sprintf("%s shift %s exact %s, winner %s, TCB verified.", fam, shift, val, solver)
		default:
			return fmt.Sprintf("Found an exact verified number for %s at shift %s: the threshold is %s, solved by %s and double-checked.", fam, shift, val, solver)
		}

	case "conjecture_refuted":
		formula := HumanizeMath(strMeta(meta, "formula"))
		shift := strMeta(meta, "shift")
		actual := strMeta(meta, "actual")
		switch persona {
		case PersonaReferee:
			return fmt.Sprintf("Conjecture %s is formally refuted at shift %s, where the certified value is %s. Recorded in failure memory.", formula, shift, actual)
		case PersonaResearcher:
			return fmt.Sprintf("Refuted %s at shift %s, actual %s. Logged to failure memory.", formula, shift, actual)
		default:
			return fmt.Sprintf("Caught a false guess! The formula %s fails at shift %s because the real verified answer is %s. Saved to memory so we never repeat it.", formula, shift, actual)
		}

	case "infinite_theorem":
		formula := HumanizeMath(strMeta(meta, "formula"))
		minShift := strMeta(meta, "min_shift")
		lit := strMeta(meta, "literature_status")
		engine := strMeta(meta, "engine")
		switch persona {
		case PersonaReferee:
			return fmt.Sprintf("Infinite theorem verified in Lean 4 pure kernel: for all c at least %s, value equals %s. Zero sorry, standard axioms only. Novelty status remains %s.", minShift, formula, lit)
		case PersonaResearcher:
			return fmt.Sprintf("Lean 4 infinite lift proved via %s: for all c at least %s, %s. Status %s.", engine, minShift, formula, lit)
		default:
			return fmt.Sprintf("Major breakthrough proved in Lean 4! For every c from %s upward to infinity, the exact answer is %s, with zero shortcuts.", minShift, formula)
		}

	case "algebra_cert":
		goal := HumanizeMath(strMeta(meta, "goal"))
		switch status {
		case "PROVED":
			switch persona {
			case PersonaReferee:
				return fmt.Sprintf("Algebraic claim %s verified by Noether's frozen kernel with an exact certificate.", goal)
			case PersonaResearcher:
				return fmt.Sprintf("Algebra proved: %s. %s.", goal, detail)
			default:
				return fmt.Sprintf("Algebraic proof verified: %s holds everywhere, certified by Noether's kernel.", goal)
			}
		case "REFUTED":
			switch persona {
			case PersonaReferee:
				return fmt.Sprintf("Algebraic claim %s is formally refuted: %s.", goal, detail)
			case PersonaResearcher:
				return fmt.Sprintf("Algebra refuted: %s. %s.", goal, detail)
			default:
				return fmt.Sprintf("That algebraic claim is false: %s was disproved with an exact counterexample. %s.", goal, detail)
			}
		default:
			switch persona {
			case PersonaReferee:
				return fmt.Sprintf("Rejected unverified claim %s: kernel refused certificate. Epistemic status remains unknown.", goal)
			case PersonaResearcher:
				return fmt.Sprintf("Algebra certificate rejected for %s: status unknown.", goal)
			default:
				return fmt.Sprintf("Noether's kernel rejected the proof for %s, so it stays marked unknown rather than proved.", goal)
			}
		}

	case "ledger_audit":
		if status == "OK" || status == "PROVED" {
			switch persona {
			case PersonaReferee:
				return fmt.Sprintf("Independent ledger audit passed with zero errors: %s.", detail)
			case PersonaResearcher:
				return fmt.Sprintf("Audit valid: %s.", detail)
			default:
				return fmt.Sprintf("Everything checks out cleanly! The full cryptographic ledger audit passed: %s.", detail)
			}
		}
		return fmt.Sprintf("Warning! Ledger audit failed: %s.", detail)

	case "flashback":
		switch persona {
		case PersonaReferee:
			return fmt.Sprintf("Workspace flashback operation completed: %s.", detail)
		default:
			return fmt.Sprintf("Checkpoint updated: %s.", detail)
		}

	default:
		if detail != "" {
			return fmt.Sprintf("%s: %s", title, detail)
		}
		return title
	}
}

// SpeakLocal plays spoken text through the host's local TTS binary if available
// (macOS `say`, Linux `espeak-ng` or `espeak`). Returns true if an audio binary ran.
func SpeakLocal(text string) bool {
	text = strings.TrimSpace(text)
	if text == "" {
		return false
	}
	var bin string
	var args []string
	if runtime.GOOS == "darwin" {
		if p, err := exec.LookPath("say"); err == nil {
			bin, args = p, []string{text}
		}
	} else {
		if p, err := exec.LookPath("espeak-ng"); err == nil {
			bin, args = p, []string{text}
		} else if p, err := exec.LookPath("espeak"); err == nil {
			bin, args = p, []string{text}
		}
	}
	if bin == "" {
		return false
	}
	return exec.Command(bin, args...).Run() == nil
}

// Hub broadcasts real-time one-way narration Events to SSE/Web/Voice subscribers
// and retains a bounded recent history for late-joining clients.
type Hub struct {
	mu      sync.Mutex
	seq     int
	maxHist int
	history []Event
	subs    map[chan Event]struct{}
	persona Persona
}

// NewHub creates a narration Hub with the given default persona and history cap.
func NewHub(persona Persona, maxHistory int) *Hub {
	if persona == "" {
		persona = PersonaSimple
	}
	if maxHistory <= 0 {
		maxHistory = 200
	}
	return &Hub{
		maxHist: maxHistory,
		subs:    make(map[chan Event]struct{}),
		persona: persona,
	}
}

// Persona returns the Hub's current default persona.
func (h *Hub) Persona() Persona {
	h.mu.Lock()
	defer h.mu.Unlock()
	return h.persona
}

// SetPersona updates the Hub's default persona for future events.
func (h *Hub) SetPersona(p Persona) {
	h.mu.Lock()
	defer h.mu.Unlock()
	h.persona = p
}

// Publish renders and broadcasts a narration event to all live subscribers.
func (h *Hub) Publish(kind, status, title, detail string, meta map[string]any) Event {
	h.mu.Lock()
	p := h.persona
	h.seq++
	ev := Render(p, kind, status, title, detail, meta)
	ev.Seq = h.seq
	h.history = append(h.history, ev)
	if len(h.history) > h.maxHist {
		h.history = h.history[len(h.history)-h.maxHist:]
	}
	for ch := range h.subs {
		select {
		case ch <- ev:
		default:
			// Never block math execution on a slow audio/UI listener.
		}
	}
	h.mu.Unlock()
	return ev
}

// History returns a copy of recent narration events.
func (h *Hub) History() []Event {
	h.mu.Lock()
	defer h.mu.Unlock()
	out := make([]Event, len(h.history))
	copy(out, h.history)
	return out
}

// Subscribe returns a live channel of future Events and an unsubscribe func.
func (h *Hub) Subscribe() (<-chan Event, func()) {
	ch := make(chan Event, 32)
	h.mu.Lock()
	h.subs[ch] = struct{}{}
	h.mu.Unlock()
	unsub := func() {
		h.mu.Lock()
		if _, ok := h.subs[ch]; ok {
			delete(h.subs, ch)
			close(ch)
		}
		h.mu.Unlock()
	}
	return ch, unsub
}

// FormatJSONLine marshals an Event as a compact JSON line.
func (e Event) FormatJSONLine() string {
	b, _ := json.Marshal(e)
	return string(b)
}
