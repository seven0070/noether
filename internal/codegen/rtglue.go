package codegen

import (
	"embed"
	"sort"
	"strings"
)

// rtglueFS holds the hand-written glue between compiled programs and the vendored reference engines
// (argument decoding, result records, certificate construction). Each file has a header of
// "//noe:when <marker>..." lines: the file is linked into a program when its code mentions a marker
// (glue may in turn mention the markers of other glue or of vendored engines).
//
//go:embed rtglue/*.txt
var rtglueFS embed.FS

type gluePkg struct {
	name    string
	when    []string
	imports [][2]string
	src     string
}

var gluePkgs = func() []*gluePkg {
	ents, err := rtglueFS.ReadDir("rtglue")
	if err != nil {
		panic(err)
	}
	var out []*gluePkg
	for _, e := range ents {
		b, err := rtglueFS.ReadFile("rtglue/" + e.Name())
		if err != nil {
			panic(err)
		}
		p := &gluePkg{name: strings.TrimSuffix(e.Name(), ".txt")}
		var body strings.Builder
		for _, line := range strings.Split(string(b), "\n") {
			switch {
			case strings.HasPrefix(line, "//noe:import "):
				f := strings.Fields(line)
				alias := f[1]
				if alias == "-" {
					alias = ""
				}
				p.imports = append(p.imports, [2]string{alias, f[2]})
			case strings.HasPrefix(line, "//noe:when "):
				p.when = append(p.when, strings.Fields(strings.TrimPrefix(line, "//noe:when "))...)
			default:
				body.WriteString(line)
				body.WriteByte('\n')
			}
		}
		p.src = body.String()
		out = append(out, p)
	}
	sort.Slice(out, func(i, j int) bool { return out[i].name < out[j].name })
	return out
}()

// glueRuntime returns the glue sections (closed under mentions) needed by code.
func glueRuntime(code string) (imports [][2]string, src string) {
	used := map[string]bool{}
	text := code
	var b strings.Builder
	for changed := true; changed; {
		changed = false
		for _, p := range gluePkgs {
			if used[p.name] {
				continue
			}
			for _, m := range p.when {
				if strings.Contains(text, m) {
					used[p.name] = true
					changed = true
					text += p.src
					break
				}
			}
		}
	}
	seen := map[[2]string]bool{}
	for _, p := range gluePkgs {
		if !used[p.name] {
			continue
		}
		for _, im := range p.imports {
			if !seen[im] {
				seen[im] = true
				imports = append(imports, im)
			}
		}
		b.WriteString("\n// ---- glue: " + p.name + " ----\n")
		b.WriteString(p.src)
	}
	return imports, b.String()
}
