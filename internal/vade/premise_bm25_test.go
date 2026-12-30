package vade

import (
	"strings"
	"testing"
)

func TestLocalPremiseIndexSubstrateBM25(t *testing.T) {
	idx, err := BuildLocalPremiseIndex("", "../../substrate")
	if err != nil {
		t.Fatalf("BuildLocalPremiseIndex: %v", err)
	}
	if idx.Count() < 150 {
		t.Fatalf("expected >= 150 indexed substrate decls, got %d", idx.Count())
	}

	res := idx.Search("erdos straus mordell mod1 family", 5)
	if !res.OK || res.Method != "bm25_fields" || len(res.Results) == 0 {
		t.Fatalf("unexpected BM25 search result: %+v", res)
	}
	if res.Results[0].Name != "erdos_straus_mordell_mod1_family" || res.Results[0].Source != "PINNED_SUBSTRATE" {
		t.Fatalf("expected top hit erdos_straus_mordell_mod1_family (PINNED_SUBSTRATE), got %+v", res.Results[0])
	}
	if res.Results[0].Score <= 0 || res.Results[0].Line <= 0 || res.Results[0].Signature == "" {
		t.Fatalf("incomplete hit metadata: %+v", res.Results[0])
	}

	// Empty & long queries should be handled safely without panics.
	empty := idx.Search("   ", 5)
	if !empty.OK || len(empty.Results) != 0 {
		t.Fatalf("expected empty results for blank query, got %+v", empty)
	}
	longQ := strings.Repeat("mordell ", 50)
	capped := idx.Search(longQ, 3)
	if len(capped.Query) > bm25MaxQuery || len(capped.Results) == 0 {
		t.Fatalf("expected query capped to %d chars with hits, got len=%d hits=%d", bm25MaxQuery, len(capped.Query), len(capped.Results))
	}
}
