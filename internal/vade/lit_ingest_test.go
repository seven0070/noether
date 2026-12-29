package vade

import (
	"context"
	"strings"
	"testing"
	"time"
)

func TestParseAllFiveLiteratureFormats(t *testing.T) {
	arxivXML := []byte(`<?xml version="1.0" encoding="UTF-8"?>
<feed xmlns="http://www.w3.org/2005/Atom">
  <entry>
    <id>http://arxiv.org/abs/2612.00001</id>
    <title>Prime Bounds for Goldbach Conjecture</title>
    <summary>A theorem and lemma bounding prime gaps.</summary>
    <author><name>Ada Lovelace</name></author>
    <author><name>Emmy Noether</name></author>
  </entry>
</feed>`)
	recs, err := ParseArxivAtomXML(arxivXML)
	if err != nil || len(recs) != 1 {
		t.Fatalf("ParseArxivAtomXML failed: len=%d err=%v", len(recs), err)
	}
	if !strings.Contains(recs[0].Title, "Goldbach") || recs[0].ExternalID == "" {
		t.Fatalf("unexpected arxiv record: %+v", recs[0])
	}

	seJSON := []byte(`{"items":[{"question_id":42,"title":"Collatz modular bound","body":"<p>Lemma check</p>","tags":["nt"],"link":"https://mathoverflow.net/q/42"}]}`)
	seRecs, err := ParseStackExchangeJSON(seJSON)
	if err != nil || len(seRecs) != 1 || seRecs[0].ExternalID != "42" {
		t.Fatalf("ParseStackExchangeJSON failed: %+v err=%v", seRecs, err)
	}

	zulipJSON := []byte(`{"messages":[{"id":9,"subject":"Lean formal proof","content":"Using omega","sender_full_name":"Researcher"}]}`)
	zRecs, err := ParseZulipJSON(zulipJSON)
	if err != nil || len(zRecs) != 1 || zRecs[0].Title != "Lean formal proof" {
		t.Fatalf("ParseZulipJSON failed: %+v err=%v", zRecs, err)
	}

	ghJSON := []byte(`[{"id":7,"name":"v40.0.0","tag_name":"v40.0.0","body":"release notes","html_url":"https://github.com/seven0070/noether/releases/tag/v40.0.0"}]`)
	ghRecs, err := ParseGitHubJSON(ghJSON)
	if err != nil || len(ghRecs) != 1 || ghRecs[0].Title != "v40.0.0" {
		t.Fatalf("ParseGitHubJSON failed: %+v err=%v", ghRecs, err)
	}

	htmlRaw := []byte(`<html><head><title>Noether Page</title><style>.x{color:red}</style><script>alert(1)</script></head><body><h1>Hello</h1><p>World &amp; Proof</p></body></html>`)
	web := ExtractHTMLText(htmlRaw)
	if web.Title != "Noether Page" || !strings.Contains(web.Body, "World & Proof") || strings.Contains(web.Body, "alert(1)") {
		t.Fatalf("ExtractHTMLText unexpected: %+v", web)
	}
}

func TestLiteratureIngestorAllowlistCacheDedupRankAndQuarantineGate(t *testing.T) {
	home := t.TempDir()
	calls := 0
	var sleeps int
	now := time.Date(2026, 12, 29, 0, 0, 0, 0, time.UTC)
	rl := NewHostRateLimiter(1*time.Second, func() time.Time { return now }, func(d time.Duration) {
		sleeps++
		now = now.Add(d)
	})
	arxivBody := []byte(`<?xml version="1.0" encoding="UTF-8"?>
<feed xmlns="http://www.w3.org/2005/Atom">
  <entry>
    <id>http://arxiv.org/abs/2612.00001</id>
    <title>Goldbach Prime Conjecture</title>
    <summary>A modular lemma.</summary>
  </entry>
  <entry>
    <id>http://arxiv.org/abs/2612.00002</id>
    <title>Unrelated Essay</title>
    <summary>Mentions conjecture once in body.</summary>
  </entry>
</feed>`)
	moBody := []byte(`{"items":[{"question_id":101,"title":"Goldbach Prime Conjecture","body":"A modular lemma."}]}`)

	ing, err := NewLiteratureIngestor(IngestOptions{
		Home:        home,
		RateLimiter: rl,
		NowFn:       func() time.Time { return now },
		Fetcher: func(_ context.Context, rawURL string) ([]byte, int, error) {
			calls++
			if strings.Contains(rawURL, "arxiv") {
				return arxivBody, 200, nil
			}
			return moBody, 200, nil
		},
	})
	if err != nil {
		t.Fatalf("NewLiteratureIngestor: %v", err)
	}

	// Non-allowlisted host MUST fail closed.
	if _, _, err := ing.Ingest(context.Background(), "https://evil.example.com/feed", "web"); err == nil {
		t.Fatal("expected non-allowlisted host to be rejected")
	}
	// Non-http scheme MUST fail closed.
	if _, _, err := ing.Ingest(context.Background(), "file:///etc/passwd", "web"); err == nil {
		t.Fatal("expected non-http scheme to be rejected")
	}

	// First fetch hits fetcher.
	items, cached, err := ing.Ingest(context.Background(), ArxivLiveSampleURL, "arxiv")
	if err != nil || cached || len(items) != 2 || calls != 1 {
		t.Fatalf("first ingest failed: len=%d cached=%v calls=%d err=%v", len(items), cached, calls, err)
	}
	// Second fetch hits cache: zero additional network calls.
	items2, cached2, err := ing.Ingest(context.Background(), ArxivLiveSampleURL, "arxiv")
	if err != nil || !cached2 || len(items2) != 2 || calls != 1 {
		t.Fatalf("cache hit failed: len=%d cached=%v calls=%d err=%v", len(items2), cached2, calls, err)
	}
	// Second source with duplicate content.
	moItems, _, err := ing.Ingest(context.Background(), MathOverflowLiveSampleURL, "mathoverflow")
	if err != nil || len(moItems) != 1 || calls != 2 {
		t.Fatalf("mathoverflow ingest failed: len=%d calls=%d err=%v", len(moItems), calls, err)
	}

	// All items land EXTERNAL_UNVERIFIED / QUARANTINED.
	all := append(append([]ExternalItem{}, items...), moItems...)
	for _, it := range all {
		if it.Label != ExternalUnverifiedLabel || it.Status != QuarantineStatusPending {
			t.Fatalf("expected QUARANTINED/EXTERNAL_UNVERIFIED, got %s/%s", it.Label, it.Status)
		}
	}

	// Cross-source deduplication reports the duplicate cleanly.
	unique, dups := DeduplicateExternalItems(all)
	if len(unique) != 2 || len(dups) != 1 {
		t.Fatalf("dedup mismatch: unique=%d dups=%d", len(unique), len(dups))
	}

	// Relevance ranker weighs title hits 2x body hits.
	ranked := RankExternalItems(unique, nil)
	if ranked[0].Title != "Goldbach Prime Conjecture" || ranked[0].Relevance.Score <= ranked[1].Relevance.Score {
		t.Fatalf("unexpected ranking: %+v", ranked)
	}
	// Verify title hit alone is 2x body hit alone.
	titleOnly := RankFrontierRelevance("conjecture", "", nil)
	bodyOnly := RankFrontierRelevance("", "conjecture", nil)
	if titleOnly.Score != 2*bodyOnly.Score {
		t.Fatalf("expected title weight 2x body weight: title=%v body=%v", titleOnly.Score, bodyOnly.Score)
	}

	// Fail-closed quarantine promotion gate.
	id := items[0].ID
	if err := ing.Store().PromoteQuarantinedItem(id, true, false, "alice"); err == nil {
		t.Fatal("expected promotion without human approval to fail")
	}
	if err := ing.Store().PromoteQuarantinedItem(id, false, true, "alice"); err == nil {
		t.Fatal("expected promotion without verifier pass to fail")
	}
	if err := ing.Store().PromoteQuarantinedItem(id, false, false, "alice"); err == nil {
		t.Fatal("expected promotion without verifier & human to fail")
	}
	if err := ing.Store().PromoteQuarantinedItem(id, true, true, "alice"); err != nil {
		t.Fatalf("expected promotion with verifier+human to succeed: %v", err)
	}

	// Persistence across reopen.
	reopened, err := OpenQuarantineStore(home)
	if err != nil {
		t.Fatalf("OpenQuarantineStore: %v", err)
	}
	got, ok := reopened.Get(id)
	if !ok || got.Status != QuarantineStatusPromoted || got.Reviewer != "alice" {
		t.Fatalf("persisted promotion mismatch: ok=%v item=%+v", ok, got)
	}
}
