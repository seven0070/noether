package codegen

import (
	"embed"
	"sort"
	"strings"
)

// rtvendorFS holds the engine sources derived from the reference implementation by tools/vendorrt
// (go run ./tools/vendorrt). Each file is one pruned, identifier-prefixed package ("noeV<pkg>_Name");
// a header of "//noe:import" / "//noe:deps" comments names its standard-library imports and the vendored
// packages it needs. They are linked into a generated program only when its code references them.
//
//go:embed rtvendor/*.txt
var rtvendorFS embed.FS

type vendorPkg struct {
	name    string
	imports [][2]string // alias ("" for none), path
	deps    []string
	src     string
}

var vendorPkgs = func() map[string]*vendorPkg {
	m := map[string]*vendorPkg{}
	ents, err := rtvendorFS.ReadDir("rtvendor")
	if err != nil {
		panic(err)
	}
	for _, e := range ents {
		b, err := rtvendorFS.ReadFile("rtvendor/" + e.Name())
		if err != nil {
			panic(err)
		}
		p := &vendorPkg{name: strings.TrimSuffix(e.Name(), ".txt")}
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
			case strings.HasPrefix(line, "//noe:deps"):
				p.deps = strings.Fields(strings.TrimPrefix(line, "//noe:deps"))
			default:
				body.WriteString(line)
				body.WriteByte('\n')
			}
		}
		p.src = body.String()
		m[p.name] = p
	}
	return m
}()

// vendorRuntime returns the vendored package sources (and their extra imports) needed by code,
// including transitive vendored dependencies.
func vendorRuntime(code string) (imports [][2]string, src string) {
	need := map[string]bool{}
	var add func(n string)
	add = func(n string) {
		if need[n] {
			return
		}
		need[n] = true
		for _, d := range vendorPkgs[n].deps {
			add(d)
		}
	}
	for n := range vendorPkgs {
		if strings.Contains(code, "noeV"+n+"_") {
			add(n)
		}
	}
	if len(need) == 0 {
		return nil, ""
	}
	var names []string
	for n := range need {
		names = append(names, n)
	}
	sort.Strings(names)
	seen := map[[2]string]bool{}
	var b strings.Builder
	b.WriteString("\n// ---- vendored reference engines (tools/vendorrt; stdlib only) ----\n")
	for _, n := range names {
		p := vendorPkgs[n]
		for _, im := range p.imports {
			if !seen[im] {
				seen[im] = true
				imports = append(imports, im)
			}
		}
		b.WriteString("\n// ---- vendored: " + n + " ----\n")
		b.WriteString(p.src)
	}
	return imports, b.String()
}

// mergeImports adds extra imports to a "import ( ... )" header block, skipping those already present.
func mergeImports(header string, extra [][2]string) string {
	if len(extra) == 0 {
		return header
	}
	have := map[string]bool{}
	for _, line := range strings.Split(header, "\n") {
		l := strings.TrimSpace(line)
		if l == "" || strings.HasPrefix(l, "import") || l == ")" {
			continue
		}
		have[l] = true
	}
	i := strings.LastIndex(header, ")")
	var add strings.Builder
	for _, im := range extra {
		l := "\"" + im[1] + "\""
		if im[0] != "" {
			l = im[0] + " " + l
		}
		if have[l] {
			continue
		}
		have[l] = true
		add.WriteString("\t" + l + "\n")
	}
	return header[:i] + add.String() + header[i:]
}
