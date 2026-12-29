package vade

import (
	"encoding/binary"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"math"
	"os"
	"path/filepath"
	"sort"
	"sync"
	"time"
)

const (
	// ObservationalOnlyLabel marks telemetry outputs as outside the proof trust boundary.
	ObservationalOnlyLabel = "OBSERVATIONAL_ONLY_NOT_PROOF"

	pbWireVarint = 0
	pbWireFixed64 = 1
	pbWireBytes   = 2
	pbWireFixed32 = 5
)

// ---------------------------------------------------------------- protobuf wire primitives

// AppendVarint encodes an unsigned 64-bit integer as protobuf base-128 varint.
func AppendVarint(dst []byte, v uint64) []byte {
	for v >= 0x80 {
		dst = append(dst, byte(v)|0x80)
		v >>= 7
	}
	return append(dst, byte(v))
}

// ReadVarint decodes a protobuf base-128 varint from buf at pos.
func ReadVarint(buf []byte, pos int) (uint64, int, error) {
	var result uint64
	var shift uint
	for {
		if pos >= len(buf) {
			return 0, pos, errors.New("vade: truncated varint")
		}
		b := buf[pos]
		pos++
		result |= uint64(b&0x7f) << shift
		if b&0x80 == 0 {
			return result, pos, nil
		}
		shift += 7
		if shift >= 70 {
			return 0, pos, errors.New("vade: varint overflow")
		}
	}
}

// AppendFixed64 appends a protobuf tag+wire1 fixed64 value.
func AppendFixed64(dst []byte, fieldNo uint64, v uint64) []byte {
	dst = AppendVarint(dst, (fieldNo<<3)|pbWireFixed64)
	var b [8]byte
	binary.LittleEndian.PutUint64(b[:], v)
	return append(dst, b[:]...)
}

// ReadFixed64 reads 8 little-endian bytes from buf at pos.
func ReadFixed64(buf []byte, pos int) (uint64, int, error) {
	if pos+8 > len(buf) {
		return 0, pos, errors.New("vade: truncated fixed64")
	}
	return binary.LittleEndian.Uint64(buf[pos : pos+8]), pos + 8, nil
}

// AppendSFixed64 appends a protobuf tag+wire1 sfixed64 value.
func AppendSFixed64(dst []byte, fieldNo uint64, v int64) []byte {
	return AppendFixed64(dst, fieldNo, uint64(v))
}

// ReadSFixed64 reads a signed 64-bit little-endian integer from buf at pos.
func ReadSFixed64(buf []byte, pos int) (int64, int, error) {
	u, npos, err := ReadFixed64(buf, pos)
	return int64(u), npos, err
}

// AppendBytes appends a protobuf tag+wire2 length-delimited byte slice.
func AppendBytes(dst []byte, fieldNo uint64, payload []byte) []byte {
	dst = AppendVarint(dst, (fieldNo<<3)|pbWireBytes)
	dst = AppendVarint(dst, uint64(len(payload)))
	return append(dst, payload...)
}

// ReadBytes reads a length-delimited byte slice from buf at pos.
func ReadBytes(buf []byte, pos int) ([]byte, int, error) {
	n, npos, err := ReadVarint(buf, pos)
	if err != nil {
		return nil, pos, err
	}
	if uint64(npos)+n > uint64(len(buf)) {
		return nil, pos, errors.New("vade: truncated length-delimited field")
	}
	end := npos + int(n)
	out := make([]byte, int(n))
	copy(out, buf[npos:end])
	return out, end, nil
}

func appendTagVarint(dst []byte, fieldNo uint64, v uint64) []byte {
	dst = AppendVarint(dst, (fieldNo<<3)|pbWireVarint)
	return AppendVarint(dst, v)
}

func appendDoubleField(dst []byte, fieldNo uint64, v float64) []byte {
	return AppendFixed64(dst, fieldNo, math.Float64bits(v))
}

type pbField struct {
	wire  uint64
	uval  uint64
	bytes []byte
}

func parsePBFields(buf []byte) (map[uint64][]pbField, error) {
	out := make(map[uint64][]pbField)
	pos := 0
	for pos < len(buf) {
		key, npos, err := ReadVarint(buf, pos)
		if err != nil {
			return nil, err
		}
		pos = npos
		fieldNo := key >> 3
		wire := key & 0x07
		switch wire {
		case pbWireVarint:
			v, npos, err := ReadVarint(buf, pos)
			if err != nil {
				return nil, err
			}
			pos = npos
			out[fieldNo] = append(out[fieldNo], pbField{wire: wire, uval: v})
		case pbWireFixed64:
			v, npos, err := ReadFixed64(buf, pos)
			if err != nil {
				return nil, err
			}
			pos = npos
			out[fieldNo] = append(out[fieldNo], pbField{wire: wire, uval: v})
		case pbWireBytes:
			b, npos, err := ReadBytes(buf, pos)
			if err != nil {
				return nil, err
			}
			pos = npos
			out[fieldNo] = append(out[fieldNo], pbField{wire: wire, bytes: b})
		case pbWireFixed32:
			if pos+4 > len(buf) {
				return nil, errors.New("vade: truncated fixed32")
			}
			v := uint64(binary.LittleEndian.Uint32(buf[pos : pos+4]))
			pos += 4
			out[fieldNo] = append(out[fieldNo], pbField{wire: wire, uval: v})
		default:
			return nil, fmt.Errorf("vade: unsupported protobuf wire type %d", wire)
		}
	}
	return out, nil
}

// ---------------------------------------------------------------- OTLP wire structs & codecs

// OTLPWireAnyValue supports all 7 OTLP AnyValue variants:
// string=1, bool=2, int=3 (int64), double=4, array=5, kvlist=6, bytes=7.
type OTLPWireAnyValue struct {
	Kind   string             `json:"kind"` // string|bool|int|double|array|kvlist|bytes
	String string             `json:"string,omitempty"`
	Bool   bool               `json:"bool,omitempty"`
	Int    int64              `json:"int,omitempty"`
	Double float64            `json:"double,omitempty"`
	Array  []OTLPWireAnyValue `json:"array,omitempty"`
	KVList []OTLPWireKV       `json:"kvlist,omitempty"`
	Bytes  []byte             `json:"bytes,omitempty"`
}

// OTLPWireKV is an OTLP KeyValue pair (key=1, value=2).
type OTLPWireKV struct {
	Key   string           `json:"key"`
	Value OTLPWireAnyValue `json:"value"`
}

// EncodeOTLPWireAnyValue encodes an OTLP AnyValue message.
func EncodeOTLPWireAnyValue(v OTLPWireAnyValue) ([]byte, error) {
	switch v.Kind {
	case "string":
		return AppendBytes(nil, 1, []byte(v.String)), nil
	case "bool":
		var u uint64
		if v.Bool {
			u = 1
		}
		return appendTagVarint(nil, 2, u), nil
	case "int":
		return appendTagVarint(nil, 3, uint64(v.Int)), nil
	case "double":
		return appendDoubleField(nil, 4, v.Double), nil
	case "array":
		var inner []byte
		for _, el := range v.Array {
			enc, err := EncodeOTLPWireAnyValue(el)
			if err != nil {
				return nil, err
			}
			inner = AppendBytes(inner, 1, enc)
		}
		return AppendBytes(nil, 5, inner), nil
	case "kvlist":
		var inner []byte
		for _, kv := range v.KVList {
			enc, err := encodeOTLPWireKV(kv)
			if err != nil {
				return nil, err
			}
			inner = AppendBytes(inner, 1, enc)
		}
		return AppendBytes(nil, 6, inner), nil
	case "bytes":
		return AppendBytes(nil, 7, v.Bytes), nil
	default:
		return nil, fmt.Errorf("vade: unsupported AnyValue kind %q", v.Kind)
	}
}

// DecodeOTLPWireAnyValue decodes an OTLP AnyValue message.
func DecodeOTLPWireAnyValue(buf []byte) (OTLPWireAnyValue, error) {
	f, err := parsePBFields(buf)
	if err != nil {
		return OTLPWireAnyValue{}, err
	}
	if vs := f[1]; len(vs) > 0 {
		return OTLPWireAnyValue{Kind: "string", String: string(vs[0].bytes)}, nil
	}
	if vs := f[2]; len(vs) > 0 {
		return OTLPWireAnyValue{Kind: "bool", Bool: vs[0].uval != 0}, nil
	}
	if vs := f[3]; len(vs) > 0 {
		return OTLPWireAnyValue{Kind: "int", Int: int64(vs[0].uval)}, nil
	}
	if vs := f[4]; len(vs) > 0 {
		return OTLPWireAnyValue{Kind: "double", Double: math.Float64frombits(vs[0].uval)}, nil
	}
	if vs := f[5]; len(vs) > 0 {
		inner, err := parsePBFields(vs[0].bytes)
		if err != nil {
			return OTLPWireAnyValue{}, err
		}
		arr := make([]OTLPWireAnyValue, 0, len(inner[1]))
		for _, el := range inner[1] {
			dv, err := DecodeOTLPWireAnyValue(el.bytes)
			if err != nil {
				return OTLPWireAnyValue{}, err
			}
			arr = append(arr, dv)
		}
		return OTLPWireAnyValue{Kind: "array", Array: arr}, nil
	}
	if vs := f[6]; len(vs) > 0 {
		inner, err := parsePBFields(vs[0].bytes)
		if err != nil {
			return OTLPWireAnyValue{}, err
		}
		kvs := make([]OTLPWireKV, 0, len(inner[1]))
		for _, el := range inner[1] {
			kv, err := decodeOTLPWireKV(el.bytes)
			if err != nil {
				return OTLPWireAnyValue{}, err
			}
			kvs = append(kvs, kv)
		}
		return OTLPWireAnyValue{Kind: "kvlist", KVList: kvs}, nil
	}
	if vs := f[7]; len(vs) > 0 {
		return OTLPWireAnyValue{Kind: "bytes", Bytes: vs[0].bytes}, nil
	}
	return OTLPWireAnyValue{}, nil
}

func encodeOTLPWireKV(kv OTLPWireKV) ([]byte, error) {
	ev, err := EncodeOTLPWireAnyValue(kv.Value)
	if err != nil {
		return nil, err
	}
	out := AppendBytes(nil, 1, []byte(kv.Key))
	return AppendBytes(out, 2, ev), nil
}

func decodeOTLPWireKV(buf []byte) (OTLPWireKV, error) {
	f, err := parsePBFields(buf)
	if err != nil {
		return OTLPWireKV{}, err
	}
	var kv OTLPWireKV
	if vs := f[1]; len(vs) > 0 {
		kv.Key = string(vs[0].bytes)
	}
	if vs := f[2]; len(vs) > 0 {
		v, err := DecodeOTLPWireAnyValue(vs[0].bytes)
		if err != nil {
			return OTLPWireKV{}, err
		}
		kv.Value = v
	}
	return kv, nil
}

// OTLPWireSpanEvent corresponds to Span.Event (time=1 fixed64, name=2, attributes=3).
type OTLPWireSpanEvent struct {
	TimeUnixNano uint64       `json:"time_unix_nano"`
	Name         string       `json:"name"`
	Attributes   []OTLPWireKV `json:"attributes,omitempty"`
}

// OTLPWireSpanLink corresponds to Span.Link (trace_id=1, span_id=2, attributes=4).
type OTLPWireSpanLink struct {
	TraceID    string       `json:"trace_id"`
	SpanID     string       `json:"span_id"`
	Attributes []OTLPWireKV `json:"attributes,omitempty"`
}

// OTLPWireSpan corresponds to opentelemetry.proto.trace.v1.Span field numbers:
// trace_id=2, span_id=3, parent_span_id=5, name=6, kind=7, start=8, end=9,
// attributes=10, events=12, links=14, status=16 (code=3 inside Status).
type OTLPWireSpan struct {
	TraceID      string              `json:"trace_id"`
	SpanID       string              `json:"span_id"`
	ParentSpanID string              `json:"parent_span_id,omitempty"`
	Name         string              `json:"name"`
	Service      string              `json:"service,omitempty"`
	Kind         int                 `json:"kind"`
	StartNS      uint64              `json:"start_ns"`
	EndNS        uint64              `json:"end_ns"`
	Attributes   []OTLPWireKV        `json:"attributes,omitempty"`
	Events       []OTLPWireSpanEvent `json:"events,omitempty"`
	Links        []OTLPWireSpanLink  `json:"links,omitempty"`
	StatusCode   int                 `json:"status_code,omitempty"`
}

// EncodeOTLPWireSpan encodes an OTLP Span into protobuf wire bytes.
func EncodeOTLPWireSpan(sp OTLPWireSpan) ([]byte, error) {
	tid, err := hex.DecodeString(sp.TraceID)
	if err != nil {
		return nil, fmt.Errorf("vade: invalid trace_id hex: %w", err)
	}
	sid, err := hex.DecodeString(sp.SpanID)
	if err != nil {
		return nil, fmt.Errorf("vade: invalid span_id hex: %w", err)
	}
	out := AppendBytes(nil, 2, tid)
	out = AppendBytes(out, 3, sid)
	if sp.ParentSpanID != "" {
		pid, err := hex.DecodeString(sp.ParentSpanID)
		if err != nil {
			return nil, fmt.Errorf("vade: invalid parent_span_id hex: %w", err)
		}
		out = AppendBytes(out, 5, pid)
	}
	out = AppendBytes(out, 6, []byte(sp.Name))
	kind := sp.Kind
	if kind == 0 {
		kind = 1
	}
	out = appendTagVarint(out, 7, uint64(kind))
	out = AppendFixed64(out, 8, sp.StartNS)
	out = AppendFixed64(out, 9, sp.EndNS)
	for _, kv := range sp.Attributes {
		enc, err := encodeOTLPWireKV(kv)
		if err != nil {
			return nil, err
		}
		out = AppendBytes(out, 10, enc)
	}
	for _, ev := range sp.Events {
		eb := AppendFixed64(nil, 1, ev.TimeUnixNano)
		eb = AppendBytes(eb, 2, []byte(ev.Name))
		for _, kv := range ev.Attributes {
			ekv, err := encodeOTLPWireKV(kv)
			if err != nil {
				return nil, err
			}
			eb = AppendBytes(eb, 3, ekv)
		}
		out = AppendBytes(out, 12, eb)
	}
	for _, lk := range sp.Links {
		ltid, err := hex.DecodeString(lk.TraceID)
		if err != nil {
			return nil, err
		}
		lsid, err := hex.DecodeString(lk.SpanID)
		if err != nil {
			return nil, err
		}
		lb := AppendBytes(nil, 1, ltid)
		lb = AppendBytes(lb, 2, lsid)
		for _, kv := range lk.Attributes {
			ekv, err := encodeOTLPWireKV(kv)
			if err != nil {
				return nil, err
			}
			lb = AppendBytes(lb, 4, ekv)
		}
		out = AppendBytes(out, 14, lb)
	}
	if sp.StatusCode != 0 {
		st := appendTagVarint(nil, 3, uint64(sp.StatusCode))
		out = AppendBytes(out, 16, st)
	}
	return out, nil
}

// DecodeOTLPWireSpan decodes protobuf wire bytes into an OTLPWireSpan.
func DecodeOTLPWireSpan(buf []byte) (OTLPWireSpan, error) {
	f, err := parsePBFields(buf)
	if err != nil {
		return OTLPWireSpan{}, err
	}
	var sp OTLPWireSpan
	if vs := f[2]; len(vs) > 0 {
		sp.TraceID = hex.EncodeToString(vs[0].bytes)
	}
	if vs := f[3]; len(vs) > 0 {
		sp.SpanID = hex.EncodeToString(vs[0].bytes)
	}
	if vs := f[5]; len(vs) > 0 {
		sp.ParentSpanID = hex.EncodeToString(vs[0].bytes)
	}
	if vs := f[6]; len(vs) > 0 {
		sp.Name = string(vs[0].bytes)
	}
	if vs := f[7]; len(vs) > 0 {
		sp.Kind = int(vs[0].uval)
	}
	if vs := f[8]; len(vs) > 0 {
		sp.StartNS = vs[0].uval
	}
	if vs := f[9]; len(vs) > 0 {
		sp.EndNS = vs[0].uval
	}
	for _, fld := range f[10] {
		kv, err := decodeOTLPWireKV(fld.bytes)
		if err != nil {
			return OTLPWireSpan{}, err
		}
		sp.Attributes = append(sp.Attributes, kv)
	}
	for _, fld := range f[12] {
		ef, err := parsePBFields(fld.bytes)
		if err != nil {
			return OTLPWireSpan{}, err
		}
		var ev OTLPWireSpanEvent
		if vs := ef[1]; len(vs) > 0 {
			ev.TimeUnixNano = vs[0].uval
		}
		if vs := ef[2]; len(vs) > 0 {
			ev.Name = string(vs[0].bytes)
		}
		for _, akv := range ef[3] {
			kv, err := decodeOTLPWireKV(akv.bytes)
			if err != nil {
				return OTLPWireSpan{}, err
			}
			ev.Attributes = append(ev.Attributes, kv)
		}
		sp.Events = append(sp.Events, ev)
	}
	for _, fld := range f[14] {
		lf, err := parsePBFields(fld.bytes)
		if err != nil {
			return OTLPWireSpan{}, err
		}
		var lk OTLPWireSpanLink
		if vs := lf[1]; len(vs) > 0 {
			lk.TraceID = hex.EncodeToString(vs[0].bytes)
		}
		if vs := lf[2]; len(vs) > 0 {
			lk.SpanID = hex.EncodeToString(vs[0].bytes)
		}
		for _, akv := range lf[4] {
			kv, err := decodeOTLPWireKV(akv.bytes)
			if err != nil {
				return OTLPWireSpan{}, err
			}
			lk.Attributes = append(lk.Attributes, kv)
		}
		sp.Links = append(sp.Links, lk)
	}
	if vs := f[16]; len(vs) > 0 {
		sf, err := parsePBFields(vs[0].bytes)
		if err != nil {
			return OTLPWireSpan{}, err
		}
		if cs := sf[3]; len(cs) > 0 {
			sp.StatusCode = int(cs[0].uval)
		}
	}
	return sp, nil
}

// OTLPWireNumberDataPoint maps start=2, time=3 (fixed64), as_double=4, as_int=6 (sfixed64), attributes=7.
type OTLPWireNumberDataPoint struct {
	StartNS    uint64       `json:"start_ns"`
	TimeNS     uint64       `json:"time_ns"`
	HasInt     bool         `json:"has_int,omitempty"`
	AsInt      int64        `json:"as_int,omitempty"`
	AsDouble   float64      `json:"as_double,omitempty"`
	Attributes []OTLPWireKV `json:"attributes,omitempty"`
}

// OTLPWireMetric maps name=1, description=2, unit=3, gauge=5, sum=7.
type OTLPWireMetric struct {
	Name                   string                    `json:"name"`
	Description            string                    `json:"description,omitempty"`
	Unit                   string                    `json:"unit,omitempty"`
	Kind                   string                    `json:"kind"` // "gauge" | "sum"
	AggregationTemporality int                       `json:"aggregation_temporality,omitempty"`
	IsMonotonic            bool                      `json:"is_monotonic,omitempty"`
	DataPoints             []OTLPWireNumberDataPoint `json:"data_points,omitempty"`
}

// EncodeOTLPWireMetric encodes an OTLP Metric (Sum or Gauge) into protobuf wire bytes.
func EncodeOTLPWireMetric(m OTLPWireMetric) ([]byte, error) {
	out := AppendBytes(nil, 1, []byte(m.Name))
	if m.Description != "" {
		out = AppendBytes(out, 2, []byte(m.Description))
	}
	if m.Unit != "" {
		out = AppendBytes(out, 3, []byte(m.Unit))
	}
	var points []byte
	for _, dp := range m.DataPoints {
		pb := AppendFixed64(nil, 2, dp.StartNS)
		pb = AppendFixed64(pb, 3, dp.TimeNS)
		if dp.HasInt {
			pb = AppendSFixed64(pb, 6, dp.AsInt)
		} else {
			pb = appendDoubleField(pb, 4, dp.AsDouble)
		}
		for _, kv := range dp.Attributes {
			ekv, err := encodeOTLPWireKV(kv)
			if err != nil {
				return nil, err
			}
			pb = AppendBytes(pb, 7, ekv)
		}
		points = AppendBytes(points, 1, pb)
	}
	if m.Kind == "sum" {
		temp := m.AggregationTemporality
		if temp == 0 {
			temp = 2
		}
		body := append([]byte{}, points...)
		body = appendTagVarint(body, 2, uint64(temp))
		var mono uint64
		if m.IsMonotonic {
			mono = 1
		}
		body = appendTagVarint(body, 3, mono)
		out = AppendBytes(out, 7, body)
	} else {
		out = AppendBytes(out, 5, points)
	}
	return out, nil
}

// DecodeOTLPWireMetric decodes an OTLP Metric (Sum or Gauge) from protobuf wire bytes.
func DecodeOTLPWireMetric(buf []byte) (OTLPWireMetric, error) {
	f, err := parsePBFields(buf)
	if err != nil {
		return OTLPWireMetric{}, err
	}
	var m OTLPWireMetric
	if vs := f[1]; len(vs) > 0 {
		m.Name = string(vs[0].bytes)
	}
	if vs := f[2]; len(vs) > 0 {
		m.Description = string(vs[0].bytes)
	}
	if vs := f[3]; len(vs) > 0 {
		m.Unit = string(vs[0].bytes)
	}
	var bodyBytes []byte
	if vs := f[7]; len(vs) > 0 {
		m.Kind = "sum"
		bodyBytes = vs[0].bytes
	} else if vs := f[5]; len(vs) > 0 {
		m.Kind = "gauge"
		bodyBytes = vs[0].bytes
	} else {
		m.Kind = "gauge"
	}
	if len(bodyBytes) > 0 {
		bf, err := parsePBFields(bodyBytes)
		if err != nil {
			return OTLPWireMetric{}, err
		}
		if m.Kind == "sum" {
			if vs := bf[2]; len(vs) > 0 {
				m.AggregationTemporality = int(vs[0].uval)
			}
			if vs := bf[3]; len(vs) > 0 {
				m.IsMonotonic = vs[0].uval != 0
			}
		}
		for _, fld := range bf[1] {
			df, err := parsePBFields(fld.bytes)
			if err != nil {
				return OTLPWireMetric{}, err
			}
			var dp OTLPWireNumberDataPoint
			if vs := df[2]; len(vs) > 0 {
				dp.StartNS = vs[0].uval
			}
			if vs := df[3]; len(vs) > 0 {
				dp.TimeNS = vs[0].uval
			}
			if vs := df[6]; len(vs) > 0 {
				dp.HasInt = true
				dp.AsInt = int64(vs[0].uval)
			} else if vs := df[4]; len(vs) > 0 {
				dp.AsDouble = math.Float64frombits(vs[0].uval)
			}
			for _, akv := range df[7] {
				kv, err := decodeOTLPWireKV(akv.bytes)
				if err != nil {
					return OTLPWireMetric{}, err
				}
				dp.Attributes = append(dp.Attributes, kv)
			}
			m.DataPoints = append(m.DataPoints, dp)
		}
	}
	return m, nil
}

// OTLPWireLogRecord maps time=1, observed=2 (fixed64), severity_number=3,
// severity_text=4, body=5 (AnyValue), attributes=6, trace_id=9, span_id=10.
type OTLPWireLogRecord struct {
	TimeNS         uint64            `json:"time_ns"`
	ObservedNS     uint64            `json:"observed_ns"`
	SeverityNumber int               `json:"severity_number"`
	SeverityText   string            `json:"severity_text,omitempty"`
	Body           *OTLPWireAnyValue `json:"body,omitempty"`
	Attributes     []OTLPWireKV      `json:"attributes,omitempty"`
	TraceID        string            `json:"trace_id,omitempty"`
	SpanID         string            `json:"span_id,omitempty"`
}

// EncodeOTLPWireLogRecord encodes an OTLP LogRecord into protobuf wire bytes.
func EncodeOTLPWireLogRecord(rec OTLPWireLogRecord) ([]byte, error) {
	obs := rec.ObservedNS
	if obs == 0 {
		obs = rec.TimeNS
	}
	sev := rec.SeverityNumber
	if sev == 0 {
		sev = 9
	}
	out := AppendFixed64(nil, 1, rec.TimeNS)
	out = AppendFixed64(out, 2, obs)
	out = appendTagVarint(out, 3, uint64(sev))
	if rec.SeverityText != "" {
		out = AppendBytes(out, 4, []byte(rec.SeverityText))
	}
	if rec.Body != nil {
		eb, err := EncodeOTLPWireAnyValue(*rec.Body)
		if err != nil {
			return nil, err
		}
		out = AppendBytes(out, 5, eb)
	}
	for _, kv := range rec.Attributes {
		ekv, err := encodeOTLPWireKV(kv)
		if err != nil {
			return nil, err
		}
		out = AppendBytes(out, 6, ekv)
	}
	if rec.TraceID != "" {
		tid, err := hex.DecodeString(rec.TraceID)
		if err != nil {
			return nil, err
		}
		out = AppendBytes(out, 9, tid)
	}
	if rec.SpanID != "" {
		sid, err := hex.DecodeString(rec.SpanID)
		if err != nil {
			return nil, err
		}
		out = AppendBytes(out, 10, sid)
	}
	return out, nil
}

// DecodeOTLPWireLogRecord decodes an OTLP LogRecord from protobuf wire bytes.
func DecodeOTLPWireLogRecord(buf []byte) (OTLPWireLogRecord, error) {
	f, err := parsePBFields(buf)
	if err != nil {
		return OTLPWireLogRecord{}, err
	}
	var rec OTLPWireLogRecord
	if vs := f[1]; len(vs) > 0 {
		rec.TimeNS = vs[0].uval
	}
	if vs := f[2]; len(vs) > 0 {
		rec.ObservedNS = vs[0].uval
	}
	if vs := f[3]; len(vs) > 0 {
		rec.SeverityNumber = int(vs[0].uval)
	}
	if vs := f[4]; len(vs) > 0 {
		rec.SeverityText = string(vs[0].bytes)
	}
	if vs := f[5]; len(vs) > 0 {
		bv, err := DecodeOTLPWireAnyValue(vs[0].bytes)
		if err != nil {
			return OTLPWireLogRecord{}, err
		}
		rec.Body = &bv
	}
	for _, akv := range f[6] {
		kv, err := decodeOTLPWireKV(akv.bytes)
		if err != nil {
			return OTLPWireLogRecord{}, err
		}
		rec.Attributes = append(rec.Attributes, kv)
	}
	if vs := f[9]; len(vs) > 0 {
		rec.TraceID = hex.EncodeToString(vs[0].bytes)
	}
	if vs := f[10]; len(vs) > 0 {
		rec.SpanID = hex.EncodeToString(vs[0].bytes)
	}
	return rec, nil
}

// ---------------------------------------------------------------- gRPC framing

// EncodeGRPCFrame wraps payload in a 5-byte uncompressed gRPC frame header.
func EncodeGRPCFrame(payload []byte) []byte {
	out := make([]byte, 5+len(payload))
	out[0] = 0x00 // uncompressed
	binary.BigEndian.PutUint32(out[1:5], uint32(len(payload)))
	copy(out[5:], payload)
	return out
}

// DecodeGRPCFrames decodes one or more length-prefixed gRPC frames,
// rejecting truncated or compressed frames.
func DecodeGRPCFrames(buf []byte) ([][]byte, error) {
	frames := make([][]byte, 0)
	pos := 0
	for pos < len(buf) {
		if pos+5 > len(buf) {
			return nil, errors.New("vade: truncated gRPC frame header")
		}
		if buf[pos] != 0 {
			return nil, errors.New("vade: compressed gRPC frames not supported")
		}
		length := binary.BigEndian.Uint32(buf[pos+1 : pos+5])
		pos += 5
		if uint64(pos)+uint64(length) > uint64(len(buf)) {
			return nil, errors.New("vade: truncated gRPC frame body")
		}
		frame := make([]byte, int(length))
		copy(frame, buf[pos:pos+int(length)])
		frames = append(frames, frame)
		pos += int(length)
	}
	return frames, nil
}

// ---------------------------------------------------------------- trace waterfall

// WaterfallNode represents a span in a trace waterfall tree.
type WaterfallNode struct {
	SpanID     string          `json:"span_id"`
	Name       string          `json:"name"`
	Service    string          `json:"service"`
	StatusCode int             `json:"status_code"`
	Depth      int             `json:"depth"`
	Orphan     bool            `json:"orphan"`
	OffsetMS   float64         `json:"offset_ms"`
	DurationMS float64         `json:"duration_ms"`
	Children   []WaterfallNode `json:"children,omitempty"`
}

// TraceWaterfall is a hierarchical timing tree for one trace (observational only).
type TraceWaterfall struct {
	TraceID string          `json:"trace_id"`
	Spans   int             `json:"spans"`
	TotalMS float64         `json:"total_ms"`
	Roots   []WaterfallNode `json:"roots"`
	Label   string          `json:"label"`
}

// BuildTraceWaterfall assembles a parent/child waterfall tree with relative offsets,
// durations, and orphan flagging when parent_span_id is absent from spans.
func BuildTraceWaterfall(spans []OTLPWireSpan) TraceWaterfall {
	if len(spans) == 0 {
		return TraceWaterfall{
			Spans: 0,
			Roots: []WaterfallNode{},
			Label: ObservationalOnlyLabel,
		}
	}
	byID := make(map[string]OTLPWireSpan, len(spans))
	t0 := spans[0].StartNS
	t1 := spans[0].EndNS
	for _, sp := range spans {
		byID[sp.SpanID] = sp
		if sp.StartNS < t0 {
			t0 = sp.StartNS
		}
		if sp.EndNS > t1 {
			t1 = sp.EndNS
		}
	}
	children := make(map[string][]OTLPWireSpan)
	roots := make([]OTLPWireSpan, 0)
	for _, sp := range spans {
		if sp.ParentSpanID != "" {
			if _, ok := byID[sp.ParentSpanID]; ok {
				children[sp.ParentSpanID] = append(children[sp.ParentSpanID], sp)
				continue
			}
		}
		roots = append(roots, sp)
	}
	sort.Slice(roots, func(i, j int) bool { return roots[i].StartNS < roots[j].StartNS })

	var build func(sp OTLPWireSpan, depth int, seen map[string]bool) WaterfallNode
	build = func(sp OTLPWireSpan, depth int, seen map[string]bool) WaterfallNode {
		orphan := sp.ParentSpanID != ""
		if orphan {
			_, present := byID[sp.ParentSpanID]
			orphan = !present
		}
		node := WaterfallNode{
			SpanID:     sp.SpanID,
			Name:       sp.Name,
			Service:    sp.Service,
			StatusCode: sp.StatusCode,
			Depth:      depth,
			Orphan:     orphan,
			OffsetMS:   float64(sp.StartNS-t0) / 1e6,
			DurationMS: float64(sp.EndNS-sp.StartNS) / 1e6,
		}
		if seen[sp.SpanID] {
			return node
		}
		seen[sp.SpanID] = true
		kids := children[sp.SpanID]
		sort.Slice(kids, func(i, j int) bool { return kids[i].StartNS < kids[j].StartNS })
		for _, k := range kids {
			node.Children = append(node.Children, build(k, depth+1, seen))
		}
		return node
	}

	seen := make(map[string]bool, len(spans))
	rootNodes := make([]WaterfallNode, 0, len(roots))
	for _, r := range roots {
		rootNodes = append(rootNodes, build(r, 0, seen))
	}
	return TraceWaterfall{
		TraceID: spans[0].TraceID,
		Spans:   len(spans),
		TotalMS: float64(t1-t0) / 1e6,
		Roots:   rootNodes,
		Label:   ObservationalOnlyLabel,
	}
}

// ---------------------------------------------------------------- alert lifecycle store

// AlertRuleDef defines a rule evaluated over observational OTLP spans.
// Supported Kind values: "error_rate_window", "p95_latency", "heartbeat_missing".
type AlertRuleDef struct {
	Name      string  `json:"name"`
	Kind      string  `json:"kind"`
	Service   string  `json:"service"`
	Threshold float64 `json:"threshold"`
	MinSpans  int     `json:"min_spans"`
	WindowNS  uint64  `json:"window_ns,omitempty"`
}

// AlertLifecycleEvent records a FIRING or RESOLVED transition persisted to disk.
type AlertLifecycleEvent struct {
	Rule      string  `json:"rule"`
	Service   string  `json:"service"`
	Kind      string  `json:"kind"`
	Status    string  `json:"status"` // FIRING | RESOLVED
	Value     float64 `json:"value"`
	Threshold float64 `json:"threshold"`
	Label     string  `json:"label"`
	AtUnixNS  uint64  `json:"at_unix_ns"`
	Delivered string  `json:"delivered"`
}

// AlertEvalReport summarizes one lifecycle evaluation pass.
type AlertEvalReport struct {
	Fired    []AlertLifecycleEvent `json:"fired"`
	Resolved []AlertLifecycleEvent `json:"resolved"`
	Active   []string              `json:"active"`
}

type alertStoreState struct {
	Active  map[string]AlertLifecycleEvent `json:"active"`
	History []AlertLifecycleEvent          `json:"history"`
}

// AlertLifecycleStore persists FIRING->RESOLVED state atomically and appends
// transitions to a local outbox JSONL file. Zero unconfigured outbound webhooks.
type AlertLifecycleStore struct {
	mu         sync.Mutex
	statePath  string
	outboxPath string
	rules      []AlertRuleDef
	state      alertStoreState
}

// OpenAlertLifecycleStore opens or initializes the alert lifecycle store under home.
func OpenAlertLifecycleStore(home string) (*AlertLifecycleStore, error) {
	resolved := ResolveNoetherHome(home)
	dir := filepath.Join(resolved, "telemetry")
	if err := os.MkdirAll(dir, 0o755); err != nil {
		return nil, err
	}
	s := &AlertLifecycleStore{
		statePath:  filepath.Join(dir, "alert_lifecycle.json"),
		outboxPath: filepath.Join(dir, "alert_outbox.jsonl"),
		state: alertStoreState{
			Active:  make(map[string]AlertLifecycleEvent),
			History: make([]AlertLifecycleEvent, 0),
		},
	}
	if raw, err := os.ReadFile(s.statePath); err == nil && len(raw) > 0 {
		if err := json.Unmarshal(raw, &s.state); err != nil {
			return nil, fmt.Errorf("vade: decode alert lifecycle store: %w", err)
		}
		if s.state.Active == nil {
			s.state.Active = make(map[string]AlertLifecycleEvent)
		}
	}
	return s, nil
}

// AddRule registers an alert rule after validating its Kind.
func (s *AlertLifecycleStore) AddRule(rule AlertRuleDef) error {
	switch rule.Kind {
	case "error_rate_window", "p95_latency", "heartbeat_missing":
	default:
		return fmt.Errorf("vade: unsupported alert rule kind %q", rule.Kind)
	}
	if rule.MinSpans <= 0 {
		rule.MinSpans = 1
	}
	s.mu.Lock()
	defer s.mu.Unlock()
	s.rules = append(s.rules, rule)
	return nil
}

// History returns all persisted alert lifecycle transitions.
func (s *AlertLifecycleStore) History() []AlertLifecycleEvent {
	s.mu.Lock()
	defer s.mu.Unlock()
	out := make([]AlertLifecycleEvent, len(s.state.History))
	copy(out, s.state.History)
	return out
}

// Evaluate evaluates all registered rules against spans at nowNS,
// persisting FIRING->RESOLVED transitions without re-firing active alerts.
func (s *AlertLifecycleStore) Evaluate(spans []OTLPWireSpan, nowNS uint64) (*AlertEvalReport, error) {
	s.mu.Lock()
	defer s.mu.Unlock()
	if nowNS == 0 {
		nowNS = uint64(time.Now().UnixNano())
	}
	rep := &AlertEvalReport{
		Fired:    make([]AlertLifecycleEvent, 0),
		Resolved: make([]AlertLifecycleEvent, 0),
		Active:   make([]string, 0),
	}

	for _, rule := range s.rules {
		breached, val, enough := evalAlertRule(rule, spans, nowNS)
		if !enough {
			continue
		}
		key := rule.Name + "@" + rule.Service
		_, isActive := s.state.Active[key]
		if breached && !isActive {
			ev := AlertLifecycleEvent{
				Rule:      rule.Name,
				Service:   rule.Service,
				Kind:      rule.Kind,
				Status:    "FIRING",
				Value:     val,
				Threshold: rule.Threshold,
				Label:     ObservationalOnlyLabel,
				AtUnixNS:  nowNS,
				Delivered: "outbox_file",
			}
			s.state.Active[key] = ev
			s.state.History = append(s.state.History, ev)
			rep.Fired = append(rep.Fired, ev)
			if err := s.appendOutboxLocked(ev); err != nil {
				return nil, err
			}
		} else if !breached && isActive {
			delete(s.state.Active, key)
			ev := AlertLifecycleEvent{
				Rule:      rule.Name,
				Service:   rule.Service,
				Kind:      rule.Kind,
				Status:    "RESOLVED",
				Value:     val,
				Threshold: rule.Threshold,
				Label:     ObservationalOnlyLabel,
				AtUnixNS:  nowNS,
				Delivered: "outbox_file",
			}
			s.state.History = append(s.state.History, ev)
			rep.Resolved = append(rep.Resolved, ev)
			if err := s.appendOutboxLocked(ev); err != nil {
				return nil, err
			}
		}
	}

	for k := range s.state.Active {
		rep.Active = append(rep.Active, k)
	}
	sort.Strings(rep.Active)
	if err := s.saveLocked(); err != nil {
		return nil, err
	}
	return rep, nil
}

func evalAlertRule(rule AlertRuleDef, spans []OTLPWireSpan, nowNS uint64) (breached bool, val float64, enough bool) {
	switch rule.Kind {
	case "heartbeat_missing":
		var last uint64
		found := false
		for _, sp := range spans {
			if rule.Service != "" && sp.Service != rule.Service {
				continue
			}
			if !found || sp.EndNS > last {
				last = sp.EndNS
				found = true
			}
		}
		if !found {
			return true, -1, true
		}
		var silenceMS float64
		if nowNS > last {
			silenceMS = float64(nowNS-last) / 1e6
		}
		return silenceMS > rule.Threshold, silenceMS, true

	case "error_rate_window":
		win := rule.WindowNS
		if win == 0 {
			win = 60_000_000_000
		}
		var minStart uint64
		if nowNS > win {
			minStart = nowNS - win
		}
		total, errs := 0, 0
		for _, sp := range spans {
			if rule.Service != "" && sp.Service != rule.Service {
				continue
			}
			if sp.StartNS < minStart {
				continue
			}
			total++
			if sp.StatusCode == OTLPSpanStatusError {
				errs++
			}
		}
		if total < rule.MinSpans {
			return false, 0, false
		}
		rate := float64(errs) / float64(total)
		return rate > rule.Threshold, rate, true

	case "p95_latency":
		durs := make([]float64, 0)
		for _, sp := range spans {
			if rule.Service != "" && sp.Service != rule.Service {
				continue
			}
			durs = append(durs, float64(sp.EndNS-sp.StartNS)/1e6)
		}
		if len(durs) < rule.MinSpans {
			return false, 0, false
		}
		sort.Float64s(durs)
		idx := ((95*len(durs))+99)/100 - 1
		if idx < 0 {
			idx = 0
		}
		if idx >= len(durs) {
			idx = len(durs) - 1
		}
		return durs[idx] > rule.Threshold, durs[idx], true
	}
	return false, 0, false
}

func (s *AlertLifecycleStore) saveLocked() error {
	data, err := json.MarshalIndent(s.state, "", "  ")
	if err != nil {
		return err
	}
	return grWriteFileAtomic(s.statePath, append(data, '\n'))
}

func (s *AlertLifecycleStore) appendOutboxLocked(ev AlertLifecycleEvent) error {
	line, err := json.Marshal(ev)
	if err != nil {
		return err
	}
	f, err := os.OpenFile(s.outboxPath, os.O_CREATE|os.O_WRONLY|os.O_APPEND, 0o644)
	if err != nil {
		return err
	}
	defer f.Close()
	_, err = f.Write(append(line, '\n'))
	return err
}
