package vade

import (
	"bytes"
	"testing"
)

func TestOTLPWireAnyValueAllSevenTypes(t *testing.T) {
	cases := []OTLPWireAnyValue{
		{Kind: "string", String: "noether"},
		{Kind: "bool", Bool: true},
		{Kind: "int", Int: -42},
		{Kind: "double", Double: 3.14159},
		{Kind: "bytes", Bytes: []byte{0xde, 0xad, 0xbe, 0xef}},
		{Kind: "array", Array: []OTLPWireAnyValue{
			{Kind: "string", String: "a"},
			{Kind: "int", Int: 7},
		}},
		{Kind: "kvlist", KVList: []OTLPWireKV{
			{Key: "domain", Value: OTLPWireAnyValue{Kind: "string", String: "number_theory"}},
		}},
	}
	for _, tc := range cases {
		enc, err := EncodeOTLPWireAnyValue(tc)
		if err != nil {
			t.Fatalf("encode %s: %v", tc.Kind, err)
		}
		dec, err := DecodeOTLPWireAnyValue(enc)
		if err != nil {
			t.Fatalf("decode %s: %v", tc.Kind, err)
		}
		if dec.Kind != tc.Kind {
			t.Fatalf("kind mismatch: got %s want %s", dec.Kind, tc.Kind)
		}
		switch tc.Kind {
		case "string":
			if dec.String != tc.String {
				t.Fatalf("string mismatch: %q != %q", dec.String, tc.String)
			}
		case "bool":
			if dec.Bool != tc.Bool {
				t.Fatalf("bool mismatch")
			}
		case "int":
			if dec.Int != tc.Int {
				t.Fatalf("int mismatch: %d != %d", dec.Int, tc.Int)
			}
		case "double":
			if dec.Double != tc.Double {
				t.Fatalf("double mismatch: %v != %v", dec.Double, tc.Double)
			}
		case "bytes":
			if !bytes.Equal(dec.Bytes, tc.Bytes) {
				t.Fatalf("bytes mismatch")
			}
		case "array":
			if len(dec.Array) != 2 || dec.Array[1].Int != 7 {
				t.Fatalf("array mismatch: %+v", dec.Array)
			}
		case "kvlist":
			if len(dec.KVList) != 1 || dec.KVList[0].Key != "domain" {
				t.Fatalf("kvlist mismatch: %+v", dec.KVList)
			}
		}
	}
}

func TestOTLPWireSpanMetricLogAndGRPCRoundTrip(t *testing.T) {
	span := OTLPWireSpan{
		TraceID:      "0102030405060708090a0b0c0d0e0f10",
		SpanID:       "0102030405060708",
		ParentSpanID: "1112131415161718",
		Name:         "lean.verify",
		Kind:         1,
		StartNS:      1000000,
		EndNS:        2500000,
		Attributes: []OTLPWireKV{
			{Key: "lemma", Value: OTLPWireAnyValue{Kind: "string", String: "ChainLemma1"}},
		},
		Events: []OTLPWireSpanEvent{
			{TimeUnixNano: 1500000, Name: "axiom_audit"},
		},
		Links: []OTLPWireSpanLink{
			{TraceID: "0102030405060708090a0b0c0d0e0f10", SpanID: "aaaaaaaaaaaaaaaa"},
		},
		StatusCode: OTLPSpanStatusError,
	}
	sbuf, err := EncodeOTLPWireSpan(span)
	if err != nil {
		t.Fatalf("EncodeOTLPWireSpan: %v", err)
	}
	sdec, err := DecodeOTLPWireSpan(sbuf)
	if err != nil {
		t.Fatalf("DecodeOTLPWireSpan: %v", err)
	}
	if sdec.Name != span.Name || sdec.TraceID != span.TraceID || sdec.StatusCode != OTLPSpanStatusError ||
		len(sdec.Events) != 1 || len(sdec.Links) != 1 || len(sdec.Attributes) != 1 {
		t.Fatalf("span round-trip mismatch: %+v", sdec)
	}

	// Metric Sum with negative sfixed64 as_int.
	metric := OTLPWireMetric{
		Name:                   "noether.delta",
		Kind:                   "sum",
		Unit:                   "1",
		AggregationTemporality: 2,
		IsMonotonic:            false,
		DataPoints: []OTLPWireNumberDataPoint{
			{StartNS: 100, TimeNS: 200, HasInt: true, AsInt: -999999999},
		},
	}
	mbuf, err := EncodeOTLPWireMetric(metric)
	if err != nil {
		t.Fatalf("EncodeOTLPWireMetric: %v", err)
	}
	mdec, err := DecodeOTLPWireMetric(mbuf)
	if err != nil {
		t.Fatalf("DecodeOTLPWireMetric: %v", err)
	}
	if mdec.Kind != "sum" || len(mdec.DataPoints) != 1 || !mdec.DataPoints[0].HasInt || mdec.DataPoints[0].AsInt != -999999999 {
		t.Fatalf("metric round-trip mismatch: %+v", mdec)
	}

	// LogRecord round-trip.
	body := OTLPWireAnyValue{Kind: "string", String: "gate refused sorry"}
	lr := OTLPWireLogRecord{
		TimeNS:         1000,
		SeverityNumber: 17,
		SeverityText:   "ERROR",
		Body:           &body,
		TraceID:        span.TraceID,
		SpanID:         span.SpanID,
	}
	lbuf, err := EncodeOTLPWireLogRecord(lr)
	if err != nil {
		t.Fatalf("EncodeOTLPWireLogRecord: %v", err)
	}
	ldec, err := DecodeOTLPWireLogRecord(lbuf)
	if err != nil {
		t.Fatalf("DecodeOTLPWireLogRecord: %v", err)
	}
	if ldec.SeverityText != "ERROR" || ldec.Body == nil || ldec.Body.String != "gate refused sorry" {
		t.Fatalf("log record round-trip mismatch: %+v", ldec)
	}

	// gRPC framing round-trip + error rejection.
	wire := append(EncodeGRPCFrame(sbuf), EncodeGRPCFrame(mbuf)...)
	frames, err := DecodeGRPCFrames(wire)
	if err != nil || len(frames) != 2 || !bytes.Equal(frames[0], sbuf) {
		t.Fatalf("gRPC multi-frame decode failed: len=%d err=%v", len(frames), err)
	}
	if _, err := DecodeGRPCFrames(wire[:3]); err == nil {
		t.Fatal("expected truncated gRPC header error")
	}
	bad := append([]byte(nil), wire...)
	bad[0] = 1 // compressed flag set
	if _, err := DecodeGRPCFrames(bad); err == nil {
		t.Fatal("expected compressed gRPC frame error")
	}
}

func TestTraceWaterfallAndAlertLifecycle(t *testing.T) {
	spans := []OTLPWireSpan{
		{TraceID: "t1", SpanID: "root", Name: "root", Service: "verifier", StartNS: 1_000_000, EndNS: 11_000_000},
		{TraceID: "t1", SpanID: "child", ParentSpanID: "root", Name: "child", Service: "verifier", StartNS: 2_000_000, EndNS: 7_000_000},
		{TraceID: "t1", SpanID: "orphan", ParentSpanID: "missing", Name: "orphan", Service: "verifier", StartNS: 3_000_000, EndNS: 4_000_000},
	}
	wf := BuildTraceWaterfall(spans)
	if wf.Spans != 3 || len(wf.Roots) != 2 || wf.TotalMS != 10 {
		t.Fatalf("unexpected waterfall: %+v", wf)
	}
	if !wf.Roots[1].Orphan || len(wf.Roots[0].Children) != 1 || wf.Roots[0].Children[0].OffsetMS != 1 {
		t.Fatalf("unexpected waterfall tree: %+v", wf.Roots)
	}

	home := t.TempDir()
	store, err := OpenAlertLifecycleStore(home)
	if err != nil {
		t.Fatalf("OpenAlertLifecycleStore: %v", err)
	}
	_ = store.AddRule(AlertRuleDef{Name: "err_win", Kind: "error_rate_window", Service: "verifier", Threshold: 0.4, MinSpans: 2, WindowNS: 10_000_000_000})
	_ = store.AddRule(AlertRuleDef{Name: "p95", Kind: "p95_latency", Service: "verifier", Threshold: 50.0, MinSpans: 2})
	_ = store.AddRule(AlertRuleDef{Name: "hb", Kind: "heartbeat_missing", Service: "verifier", Threshold: 100.0})

	// Fire all 3: high error rate, 120ms span, stale end time.
	fireSpans := []OTLPWireSpan{
		{SpanID: "1", Service: "verifier", StartNS: 1_000_000_000, EndNS: 1_120_000_000, StatusCode: OTLPSpanStatusError},
		{SpanID: "2", Service: "verifier", StartNS: 1_200_000_000, EndNS: 1_210_000_000, StatusCode: OTLPSpanStatusOK},
	}
	ev1, err := store.Evaluate(fireSpans, 2_000_000_000)
	if err != nil || len(ev1.Fired) != 3 {
		t.Fatalf("expected 3 fired alerts, got %+v err=%v", ev1, err)
	}
	// Re-evaluate while still breached: MUST NOT re-fire.
	ev2, err := store.Evaluate(fireSpans, 2_100_000_000)
	if err != nil || len(ev2.Fired) != 0 || len(ev2.Active) != 3 {
		t.Fatalf("expected 0 re-fired and 3 active, got %+v err=%v", ev2, err)
	}
	// Recover all 3: healthy, fast, fresh.
	healSpans := []OTLPWireSpan{
		{SpanID: "3", Service: "verifier", StartNS: 5_000_000_000, EndNS: 5_005_000_000, StatusCode: OTLPSpanStatusOK},
		{SpanID: "4", Service: "verifier", StartNS: 5_010_000_000, EndNS: 5_015_000_000, StatusCode: OTLPSpanStatusOK},
	}
	ev3, err := store.Evaluate(healSpans, 5_020_000_000)
	if err != nil || len(ev3.Resolved) != 3 || len(ev3.Active) != 0 {
		t.Fatalf("expected 3 resolved and 0 active, got %+v err=%v", ev3, err)
	}
	if len(store.History()) != 6 {
		t.Fatalf("expected 6 lifecycle events, got %d", len(store.History()))
	}
}
