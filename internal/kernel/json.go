package kernel

import (
	"bytes"
	"encoding/json"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"reflect"
	"strings"
)

const maxJSONDepth = 128

// checkStrictJSON validates that data contains exactly one well-formed JSON value,
// rejects duplicate object keys (case-insensitively when caseInsensitive is true),
// enforces a nesting depth cap, and rejects any trailing tokens or non-JSON garbage.
func checkStrictJSON(data []byte, caseInsensitive bool) error {
	dec := json.NewDecoder(bytes.NewReader(data))
	dec.UseNumber()
	if err := scanStrictValue(dec, 0, caseInsensitive); err != nil {
		return err
	}
	if tok, err := dec.Token(); err != io.EOF {
		if err != nil {
			return fmt.Errorf("trailing garbage after JSON value: %v", err)
		}
		return fmt.Errorf("trailing JSON token %v after value", tok)
	}
	return nil
}

func scanStrictValue(dec *json.Decoder, depth int, caseInsensitive bool) error {
	if depth > maxJSONDepth {
		return fmt.Errorf("JSON nesting depth exceeds limit %d", maxJSONDepth)
	}
	tok, err := dec.Token()
	if err != nil {
		return err
	}
	delim, ok := tok.(json.Delim)
	if !ok {
		return nil
	}
	switch delim {
	case '{':
		seen := make(map[string]struct{})
		for dec.More() {
			ktok, err := dec.Token()
			if err != nil {
				return err
			}
			key, ok := ktok.(string)
			if !ok {
				return fmt.Errorf("expected JSON object key string, got %T", ktok)
			}
			norm := key
			if caseInsensitive {
				norm = strings.ToLower(key)
			}
			if _, dup := seen[norm]; dup {
				return fmt.Errorf("duplicate JSON object key %q", key)
			}
			seen[norm] = struct{}{}
			if err := scanStrictValue(dec, depth+1, caseInsensitive); err != nil {
				return err
			}
		}
		end, err := dec.Token()
		if err != nil {
			return err
		}
		if end != json.Delim('}') {
			return fmt.Errorf("expected '}', got %v", end)
		}
		return nil
	case '[':
		for dec.More() {
			if err := scanStrictValue(dec, depth+1, caseInsensitive); err != nil {
				return err
			}
		}
		end, err := dec.Token()
		if err != nil {
			return err
		}
		if end != json.Delim(']') {
			return fmt.Errorf("expected ']', got %v", end)
		}
		return nil
	default:
		return fmt.Errorf("unexpected JSON delimiter %q", delim)
	}
}

var jsonRawMessageType = reflect.TypeOf(json.RawMessage(nil))

func structJSONFields(t reflect.Type) map[string]reflect.Type {
	fields := make(map[string]reflect.Type)
	var collect func(reflect.Type)
	collect = func(st reflect.Type) {
		for i := 0; i < st.NumField(); i++ {
			f := st.Field(i)
			if !f.IsExported() {
				continue
			}
			tag := f.Tag.Get("json")
			if tag == "-" {
				continue
			}
			name := tag
			if idx := strings.IndexByte(name, ','); idx >= 0 {
				name = name[:idx]
			}
			if f.Anonymous && name == "" {
				ft := f.Type
				for ft.Kind() == reflect.Ptr {
					ft = ft.Elem()
				}
				if ft.Kind() == reflect.Struct {
					collect(ft)
					continue
				}
			}
			if name == "" {
				name = f.Name
			}
			fields[name] = f.Type
		}
	}
	collect(t)
	return fields
}

func checkExactJSONKeys(data []byte, t reflect.Type) error {
	dec := json.NewDecoder(bytes.NewReader(data))
	dec.UseNumber()
	return scanExactKeys(dec, t, 0)
}

func skipExactValue(dec *json.Decoder, depth int) error {
	return scanStrictValue(dec, depth, true)
}

func scanExactKeys(dec *json.Decoder, t reflect.Type, depth int) error {
	if depth > maxJSONDepth {
		return fmt.Errorf("JSON nesting depth exceeds limit %d", maxJSONDepth)
	}
	for t != nil && t.Kind() == reflect.Ptr {
		t = t.Elem()
	}
	if t == nil || t == jsonRawMessageType || t.Kind() == reflect.Interface {
		return skipExactValue(dec, depth)
	}
	tok, err := dec.Token()
	if err != nil {
		return err
	}
	if tok == nil {
		return nil
	}
	delim, ok := tok.(json.Delim)
	if !ok {
		return nil
	}
	switch delim {
	case '{':
		switch t.Kind() {
		case reflect.Struct:
			allowed := structJSONFields(t)
			for dec.More() {
				ktok, err := dec.Token()
				if err != nil {
					return err
				}
				key, ok := ktok.(string)
				if !ok {
					return fmt.Errorf("expected JSON object key string, got %T", ktok)
				}
				ft, exists := allowed[key]
				if !exists {
					return fmt.Errorf("unknown or wrong-case JSON field %q", key)
				}
				if err := scanExactKeys(dec, ft, depth+1); err != nil {
					return err
				}
			}
		case reflect.Map:
			vt := t.Elem()
			for dec.More() {
				if _, err := dec.Token(); err != nil {
					return err
				}
				if err := scanExactKeys(dec, vt, depth+1); err != nil {
					return err
				}
			}
		default:
			for dec.More() {
				if _, err := dec.Token(); err != nil {
					return err
				}
				if err := skipExactValue(dec, depth+1); err != nil {
					return err
				}
			}
		}
		end, err := dec.Token()
		if err != nil {
			return err
		}
		if end != json.Delim('}') {
			return fmt.Errorf("expected '}', got %v", end)
		}
		return nil
	case '[':
		if t.Kind() == reflect.Slice || t.Kind() == reflect.Array {
			et := t.Elem()
			for dec.More() {
				if err := scanExactKeys(dec, et, depth+1); err != nil {
					return err
				}
			}
		} else {
			for dec.More() {
				if err := skipExactValue(dec, depth+1); err != nil {
					return err
				}
			}
		}
		end, err := dec.Token()
		if err != nil {
			return err
		}
		if end != json.Delim(']') {
			return fmt.Errorf("expected ']', got %v", end)
		}
		return nil
	default:
		return fmt.Errorf("unexpected JSON delimiter %q", delim)
	}
}

func decodeStrictJSON(data []byte, dst any) error {
	if err := checkStrictJSON(data, true); err != nil {
		return err
	}
	if err := checkExactJSONKeys(data, reflect.TypeOf(dst)); err != nil {
		return err
	}
	dec := json.NewDecoder(bytes.NewReader(data))
	dec.DisallowUnknownFields()
	if err := dec.Decode(dst); err != nil {
		return err
	}
	if tok, err := dec.Token(); err != io.EOF {
		if err != nil {
			return fmt.Errorf("trailing garbage after JSON value: %v", err)
		}
		return fmt.Errorf("trailing JSON token %v after value", tok)
	}
	return nil
}

// MarshalCert serializes a Cert as deterministic human-readable JSON (cert/v1).
// HTML escaping is disabled so relational/logical operators (<=, >=, &&, =>)
// remain readable in serialized proof certificates.
func MarshalCert(c *Cert) ([]byte, error) {
	if c == nil {
		return nil, certErr(errCertInvalid, "", "cannot marshal nil cert")
	}
	var buf bytes.Buffer
	enc := json.NewEncoder(&buf)
	enc.SetEscapeHTML(false)
	enc.SetIndent("", "  ")
	if err := enc.Encode(c); err != nil {
		return nil, fmt.Errorf("marshal cert: %w", err)
	}
	return buf.Bytes(), nil
}

// UnmarshalCert strictly decodes a cert/v1 JSON payload without verifying its
// digest or proof obligations. Call Verify(c) to authenticate the certificate.
func UnmarshalCert(data []byte) (*Cert, error) {
	if len(bytes.TrimSpace(data)) == 0 {
		return nil, certErr(errCertInvalid, "", "empty certificate JSON")
	}
	var c Cert
	if err := decodeStrictJSON(data, &c); err != nil {
		return nil, certErr(errCertInvalid, "", fmt.Sprintf("invalid cert JSON: %v", err))
	}
	if c.Obligations == nil {
		c.Obligations = []Obligation{}
	}
	return &c, nil
}

// WriteJSON marshals c and writes it to path, creating parent directories if needed.
func WriteJSON(path string, c *Cert) error {
	data, err := MarshalCert(c)
	if err != nil {
		return err
	}
	if dir := filepath.Dir(path); dir != "" && dir != "." {
		if err := os.MkdirAll(dir, 0o755); err != nil {
			return fmt.Errorf("create cert directory %q: %w", dir, err)
		}
	}
	if err := os.WriteFile(path, data, 0o644); err != nil {
		return fmt.Errorf("write cert %q: %w", path, err)
	}
	return nil
}

// ReadJSON reads and deserializes a cert/v1 JSON file from path.
// It does not verify the digest or obligations; callers must invoke Verify(c).
func ReadJSON(path string) (*Cert, error) {
	data, err := os.ReadFile(path)
	if err != nil {
		return nil, fmt.Errorf("read cert %q: %w", path, err)
	}
	return UnmarshalCert(data)
}
