package narrate

import (
	"strings"
	"testing"
	"time"
)

func TestPersonasAndHumanizeMath(t *testing.T) {
	if got := HumanizeMath("∀ c >= 0, 42*c + 58"); !strings.Contains(got, "for all") || !strings.Contains(got, "is at least") || !strings.Contains(got, "plus") {
		t.Fatalf("unexpected HumanizeMath: %q", got)
	}
	for _, raw := range []string{"", "simple", "referee", "researcher"} {
		if _, err := ParsePersona(raw); err != nil {
			t.Fatalf("ParsePersona(%q) failed: %v", raw, err)
		}
	}
	if _, err := ParsePersona("bogus"); err == nil {
		t.Fatal("expected unknown persona to error")
	}

	meta := map[string]any{
		"formula":           "42*c + 58",
		"min_shift":         0,
		"literature_status": "candidate-novel-unconfirmed",
		"engine":            "cps_lrat",
	}
	evSimple := Render(PersonaSimple, "infinite_theorem", "PROVED", "42c+58", "", meta)
	evRef := Render(PersonaReferee, "infinite_theorem", "PROVED", "42c+58", "", meta)
	evRes := Render(PersonaResearcher, "infinite_theorem", "PROVED", "42c+58", "", meta)

	if evSimple.Spoken == evRef.Spoken || evRef.Spoken == evRes.Spoken {
		t.Fatalf("expected distinct persona styles:\nsimple=%s\nreferee=%s\nresearcher=%s", evSimple.Spoken, evRef.Spoken, evRes.Spoken)
	}
	if !strings.Contains(evRef.Spoken, "candidate-novel-unconfirmed") {
		t.Fatalf("referee persona must mention honest novelty status: %q", evRef.Spoken)
	}
}

func TestHubPubSubAndHistoryCap(t *testing.T) {
	hub := NewHub(PersonaSimple, 3)
	ch, unsub := hub.Subscribe()
	defer unsub()

	ev := hub.Publish("algebra_cert", "REFUTED", "freshman_dream", "counterexample x=1, y=1", map[string]any{"goal": "(x + y)^3 == x^3 + y^3"})
	select {
	case got := <-ch:
		if got.Seq != 1 || got.Status != "REFUTED" || !strings.Contains(got.Spoken, "counterexample") {
			t.Fatalf("unexpected subscribed event: %+v", got)
		}
	case <-time.After(time.Second):
		t.Fatal("timed out waiting for narration event")
	}
	if ev.Seq != 1 {
		t.Fatalf("expected seq=1, got %d", ev.Seq)
	}

	for i := 0; i < 5; i++ {
		hub.Publish("flashback", "OK", "snap", "saved checkpoint", nil)
	}
	hist := hub.History()
	if len(hist) != 3 {
		t.Fatalf("expected history capped at 3, got %d", len(hist))
	}
	if hist[2].Seq != 6 {
		t.Fatalf("expected last seq=6, got %d", hist[2].Seq)
	}
}
