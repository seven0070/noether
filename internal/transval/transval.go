package transval

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"

	"noether/internal/codegen"
	"noether/internal/diag"
	"noether/internal/kernel"
	"noether/internal/pkgcert"
)

// Report records a Level 10 bounded translation validation check comparing
// Noether's reference interpreter output against the compiled Go native binary.
type Report struct {
	File            string          `json:"file"`
	RefOutput       string          `json:"ref_output"`
	CompiledOutput  string          `json:"compiled_output"`
	Equivalent      bool            `json:"equivalent"`
	VerifiedStatus  kernel.Status   `json:"verified_status"` // Honestly CHECKED (bounded execution witness)
	PackagePath     string          `json:"package_path,omitempty"`
	Package         *pkgcert.Package `json:"-"`
}

// Validate transpiles file -> Go -> native binary, runs both noetherBin and the
// compiled binary, checks exact stdout equality, and seals a Proof-Carrying Package.
func Validate(noetherBin, file, outPkg string) (Report, error) {
	srcBytes, err := os.ReadFile(file)
	if err != nil {
		return Report{}, err
	}
	tmpDir, err := os.MkdirTemp("", "noether-transval-*")
	if err != nil {
		return Report{}, err
	}
	defer os.RemoveAll(tmpDir)

	// 1. Run reference Noether interpreter.
	refCmd := exec.Command(noetherBin, "run", file)
	refCmd.Env = append(os.Environ(), "NOETHER_LEDGER=off")
	refOut, err := refCmd.CombinedOutput()
	if err != nil {
		return Report{}, fmt.Errorf("transval: reference run failed: %v\n%s", err, string(refOut))
	}

	// 2. Transpile .noe -> Go -> native binary.
	cg, err := codegen.EmitGo(file)
	if err != nil {
		return Report{}, fmt.Errorf("transval: codegen failed: %w", err)
	}
	goFile := filepath.Join(tmpDir, "main.go")
	binFile := filepath.Join(tmpDir, "compiled")
	if err := os.WriteFile(goFile, []byte(cg.GoSource), 0o644); err != nil {
		return Report{}, err
	}
	bcmd := exec.Command("go", "build", "-o", binFile, goFile)
	bcmd.Env = append(os.Environ(), "CGO_ENABLED=0")
	if bout, err := bcmd.CombinedOutput(); err != nil {
		return Report{}, fmt.Errorf("transval: go build failed: %v\n%s", err, string(bout))
	}

	// 3. Execute compiled native binary and compare exact output.
	compOut, err := exec.Command(binFile).CombinedOutput()
	if err != nil {
		return Report{}, fmt.Errorf("transval: compiled run failed: %v\n%s", err, string(compOut))
	}

	refStr := strings.TrimSpace(string(refOut))
	compStr := strings.TrimSpace(string(compOut))
	eq := refStr == compStr

	rep := Report{
		File:           file,
		RefOutput:      refStr,
		CompiledOutput: compStr,
		Equivalent:     eq,
		VerifiedStatus: kernel.StatusRefuted,
	}
	if !eq {
		return rep, fmt.Errorf("transval: output mismatch (ref=%q vs compiled=%q)", refStr, compStr)
	}

	sum := sha256.Sum256(srcBytes)
	srcSHA := hex.EncodeToString(sum[:])
	sp := diag.Span{File: filepath.Base(file), Line: 1, Col: 1}
	ob, err := kernel.NewObligation("transval_eq", sp, kernel.StatusChecked, kernel.RuleRuntimeCheck,
		fmt.Sprintf("transval_equiv(%s): ref==compiled (%q)", filepath.Base(file), compStr),
		kernel.RuntimeCheckEvidence{Contract: "noether_vm_stdout == compiled_go_stdout", Passed: true})
	if err != nil {
		return rep, err
	}
	cert := kernel.FinalizeCert(srcSHA, []kernel.Obligation{ob})
	binBytes, _ := os.ReadFile(binFile)
	pkg, err := pkgcert.Build(filepath.Base(file), srcBytes, binBytes, cert)
	if err != nil {
		return rep, err
	}
	if err := pkgcert.Verify(pkg); err != nil {
		return rep, err
	}
	if outPkg != "" {
		if err := pkgcert.WriteJSON(outPkg, pkg); err != nil {
			return rep, err
		}
		rep.PackagePath = outPkg
	}
	rep.VerifiedStatus = pkg.OverallStatus
	rep.Package = pkg
	return rep, nil
}
