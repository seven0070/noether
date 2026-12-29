package vade

import (
	"context"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

type panicRoundTripper struct{}

func (panicRoundTripper) RoundTrip(_ *http.Request) (*http.Response, error) {
	panic("network call attempted during offline replay!")
}

func TestCassetteRecordStripsSecretsAndReplaysOffline(t *testing.T) {
	secret := "sk-noether-super-secret-999"
	var gotAuth string
	ts := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		gotAuth = r.Header.Get("Authorization")
		w.Header().Set("Content-Type", "application/json")
		_, _ = w.Write([]byte(`{"choices":[{"message":{"content":"ok"}}],"usage":{"prompt_tokens":10,"completion_tokens":5}}`))
	}))
	defer ts.Close()

	cpath := filepath.Join(t.TempDir(), "cassette.json")
	rec, err := NewCassetteTransport(cpath, CassetteRecord, http.DefaultTransport)
	if err != nil {
		t.Fatalf("NewCassetteTransport record: %v", err)
	}
	sender := CassetteJSONSender(rec, 5*time.Second)
	payload := []byte(`{"model":"test","messages":[{"role":"user","content":"hi"}]}`)
	headers := map[string]string{"Authorization": "Bearer " + secret}

	body1, err := sender(context.Background(), ts.URL+"/chat/completions", payload, headers)
	if err != nil {
		t.Fatalf("record send: %v", err)
	}
	if gotAuth != "Bearer "+secret || rec.Records() != 1 {
		t.Fatalf("unexpected record state: auth=%q records=%d", gotAuth, rec.Records())
	}

	rawFile, err := os.ReadFile(cpath)
	if err != nil {
		t.Fatalf("read cassette: %v", err)
	}
	if strings.Contains(string(rawFile), secret) || strings.Contains(strings.ToLower(string(rawFile)), "authorization") {
		t.Fatalf("secret or auth header leaked into cassette file: %s", string(rawFile))
	}

	// Replay with panicking base transport proves ZERO network calls.
	rep, err := NewCassetteTransport(cpath, CassetteReplay, panicRoundTripper{})
	if err != nil {
		t.Fatalf("NewCassetteTransport replay: %v", err)
	}
	repSender := CassetteJSONSender(rep, 5*time.Second)
	body2, err := repSender(context.Background(), ts.URL+"/chat/completions", payload, map[string]string{"Authorization": "Bearer different"})
	if err != nil {
		t.Fatalf("replay send: %v", err)
	}
	if string(body1) != string(body2) || rep.Replays() != 1 {
		t.Fatalf("replay mismatch: got=%q want=%q replays=%d", string(body2), string(body1), rep.Replays())
	}

	// Cache miss MUST fail closed without calling base transport.
	if _, err := repSender(context.Background(), ts.URL+"/chat/completions", []byte(`{"model":"miss"}`), nil); err == nil {
		t.Fatal("expected fail-closed error on cassette replay miss")
	}
}
