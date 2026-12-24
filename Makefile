.PHONY: all build verify-bin wasm release-dist repro unit test diff-test race fmt-check check-deps demos negtests bench verify outsider-recheck distinct-rado-check qwen-baseline clean

BIN        := bin/noether
VERIFY_BIN := bin/noether-verify
CERT_DIR   := /tmp/noether-certs

DEMO_FILES := \
	examples/01_collatz_sieve.noe \
	examples/02_sos_and_quintic_root.noe \
	examples/03_prime_cert_gaps.noe \
	examples/04_kepler_symplectic.noe \
	examples/05_noether_buckingham.noe \
	examples/06_ramsey_r33_rup.noe \
	examples/07_verified_bsearch.noe \
	examples/08_grobner_geometry_proof.noe \
	examples/09_ramsey_r34_schur_parallel.noe \
	examples/10_quantum_schrodinger_unitarity.noe \
	examples/11_navier_stokes_2d_vortex.noe \
	examples/12_variational_revad_brachistochrone.noe \
	examples/13_bmc_protocol_and_lia_synth.noe

BENCH_DEMOS := \
	examples/01_collatz_sieve.noe \
	examples/02_sos_and_quintic_root.noe \
	examples/04_kepler_symplectic.noe \
	examples/06_ramsey_r33_rup.noe \
	examples/09_ramsey_r34_schur_parallel.noe \
	examples/11_navier_stokes_2d_vortex.noe

all: build

build: verify-bin
	@mkdir -p bin
	CGO_ENABLED=0 go build -o $(BIN) ./cmd/noether

verify-bin:
	@mkdir -p bin
	CGO_ENABLED=0 go build -o $(VERIFY_BIN) ./cmd/noether-verify

wasm:
	@mkdir -p tools/noether-symbiote/wasm
	GOOS=js GOARCH=wasm go build -trimpath -ldflags="-s -w" -o tools/noether-symbiote/wasm/noether.wasm ./cmd/noether-wasm
	@if [ -f "$$(go env GOROOT)/lib/wasm/wasm_exec.js" ]; then \
		cp "$$(go env GOROOT)/lib/wasm/wasm_exec.js" tools/noether-symbiote/wasm/wasm_exec.js; \
	elif [ -f "$$(go env GOROOT)/misc/wasm/wasm_exec.js" ]; then \
		cp "$$(go env GOROOT)/misc/wasm/wasm_exec.js" tools/noether-symbiote/wasm/wasm_exec.js; \
	else \
		echo "FAIL: wasm_exec.js not found under GOROOT=$$(go env GOROOT)" >&2; exit 1; \
	fi
	@ls -lh tools/noether-symbiote/wasm/

release-dist:
	@rm -rf dist && mkdir -p dist
	@for target in linux/amd64 linux/arm64 darwin/arm64; do \
		os=$${target%/*}; arch=$${target#*/}; \
		echo "==> Cross-compiling $$os/$$arch (CGO_ENABLED=0)..."; \
		CGO_ENABLED=0 GOOS=$$os GOARCH=$$arch go build -trimpath -ldflags="-s -w" -o "dist/noether-$$os-$$arch" ./cmd/noether; \
		CGO_ENABLED=0 GOOS=$$os GOARCH=$$arch go build -trimpath -ldflags="-s -w" -o "dist/noether-verify-$$os-$$arch" ./cmd/noether-verify; \
	done
	@cd dist && sha256sum noether-linux-amd64 noether-linux-arm64 noether-darwin-arm64 noether-verify-linux-amd64 noether-verify-linux-arm64 noether-verify-darwin-arm64 > SHA256SUMS
	@ls -lh dist/
	@cat dist/SHA256SUMS

repro: build
	./scripts/reproduce_paper.sh

unit:
	go test ./internal/... ./cmd/...

test:
	go test -v ./internal/... ./cmd/... ./tests/...

diff-test: build
	go test -count=1 -v -run 'TestVMDiffParity|TestParallelDeterminismAndSafety' ./tests/...

race:
	CGO_ENABLED=1 go test -race -count=1 ./...

fmt-check: build
	./$(BIN) fmt --check examples/ testdata/pass/

check-deps:
	@echo "==> Checking go.mod for external require directives..."
	@if grep -Eq '^[[:space:]]*require([[:space:]]|\(|$$)' go.mod; then \
		echo "FAIL: go.mod contains forbidden require directive:" >&2; \
		grep -En '^[[:space:]]*require([[:space:]]|\(|$$)' go.mod >&2; \
		exit 1; \
	fi
	@echo "==> Checking package imports are strictly stdlib or noether/......"
	@std_file=$$(mktemp); all_file=$$(mktemp); \
	trap 'rm -f "$$std_file" "$$all_file"' EXIT; \
	go list std | sort -u > "$$std_file"; \
	go list -f '{{range .Imports}}{{.}}{{"\n"}}{{end}}{{range .TestImports}}{{.}}{{"\n"}}{{end}}{{range .XTestImports}}{{.}}{{"\n"}}{{end}}' ./... \
		| grep -v '^$$' \
		| grep -v '^noether$$' \
		| grep -v '^noether/' \
		| sort -u > "$$all_file"; \
	bad=$$(comm -23 "$$all_file" "$$std_file"); \
	if [ -n "$$bad" ]; then \
		echo "FAIL: non-stdlib external imports detected:" >&2; \
		echo "$$bad" >&2; \
		exit 1; \
	fi
	@echo "PASS: zero external dependencies."

demos: build
	@mkdir -p $(CERT_DIR)
	@rm -f $(CERT_DIR)/*.cert.json
	@for f in $(DEMO_FILES); do \
		if [ ! -f "$$f" ]; then \
			echo "FAIL: missing demo file $$f" >&2; \
			exit 1; \
		fi; \
		base=$$(basename "$$f" .noe); \
		cert="$(CERT_DIR)/$$base.cert.json"; \
		echo "==> Running $$f"; \
		./$(BIN) run --cert "$$cert" "$$f"; \
		if [ -s "$$cert" ]; then \
			echo "==> Verifying certificate $$cert"; \
			./$(BIN) verify-cert "$$cert"; \
		fi; \
		if [ "$$base" = "06_ramsey_r33_rup" ]; then \
			pcert="$(CERT_DIR)/$$base.prove.cert.json"; \
			echo "==> Proving $$f (expect exit=1 overall_status=REFUTED)"; \
			rc=0; ./$(BIN) prove --cert "$$pcert" "$$f" || rc=$$?; \
			if [ "$$rc" -ne 1 ]; then \
				echo "FAIL: prove $$f expected exit=1, got $$rc" >&2; \
				exit 1; \
			fi; \
			if ! grep -Eq '"overall_status"[[:space:]]*:[[:space:]]*"REFUTED"' "$$pcert"; then \
				echo "FAIL: prove $$f missing overall_status REFUTED in $$pcert" >&2; \
				exit 1; \
			fi; \
			./$(BIN) verify-cert "$$pcert"; \
		elif [ "$$base" = "05_noether_buckingham" ] || [ "$$base" = "08_grobner_geometry_proof" ] || [ "$$base" = "09_ramsey_r34_schur_parallel" ]; then \
			pcert="$(CERT_DIR)/$$base.prove.cert.json"; \
			echo "==> Proving $$f (expect exit=2 E_VC_UNPROVED from tightened bounds VC)"; \
			rc=0; out=$$( ./$(BIN) prove --cert "$$pcert" "$$f" 2>&1 ) || rc=$$?; \
			if [ "$$rc" -ne 2 ]; then \
				echo "FAIL: prove $$f expected exit=2, got $$rc" >&2; \
				echo "$$out" >&2; \
				exit 1; \
			fi; \
			case "$$out" in \
				*E_VC_UNPROVED*|*UNKNOWN*) echo "PASS: prove $$f (exit=2 E_VC_UNPROVED)" ;; \
				*) echo "FAIL: prove $$f exit=2 missing E_VC_UNPROVED/UNKNOWN" >&2; echo "$$out" >&2; exit 1 ;; \
			esac; \
		elif [ "$$base" = "13_bmc_protocol_and_lia_synth" ]; then \
			pcert="$(CERT_DIR)/$$base.prove.cert.json"; \
			echo "==> Proving $$f (allow exit=0 or exit=1 overall_status=REFUTED)"; \
			rc=0; ./$(BIN) prove --cert "$$pcert" "$$f" || rc=$$?; \
			if [ "$$rc" -ne 0 ] && [ "$$rc" -ne 1 ]; then \
				echo "FAIL: prove $$f expected exit=0 or 1, got $$rc" >&2; \
				exit 1; \
			fi; \
			if [ "$$rc" -eq 1 ] && ! grep -Eq '"overall_status"[[:space:]]*:[[:space:]]*"REFUTED"' "$$pcert"; then \
				echo "FAIL: prove $$f exit=1 missing overall_status REFUTED in $$pcert" >&2; \
				exit 1; \
			fi; \
			./$(BIN) verify-cert "$$pcert"; \
		elif grep -Eq '\b(theorem|prove|certify)\b' "$$f"; then \
			pcert="$(CERT_DIR)/$$base.prove.cert.json"; \
			echo "==> Proving $$f"; \
			./$(BIN) prove --cert "$$pcert" "$$f"; \
			./$(BIN) verify-cert "$$pcert"; \
		fi; \
	done
	@echo "PASS: all 13 demos completed."

negtests: build
	@set -e; \
	match_code() { \
		out="$$1"; expected="$$2"; \
		OLD_IFS=$$IFS; IFS='|'; \
		for code in $$expected; do \
			case "$$out" in \
				*"$$code"*) IFS=$$OLD_IFS; return 0 ;; \
			esac; \
		done; \
		IFS=$$OLD_IFS; return 1; \
	}; \
	check_fail() { \
		name="$$1"; cmd="$$2"; expected="$$3"; \
		echo "==> Negtest $$name"; \
		rc=0; out=$$(eval "$$cmd" 2>&1) || rc=$$?; \
		if [ "$$rc" -eq 0 ]; then \
			echo "FAIL: $$name unexpectedly exited 0" >&2; \
			echo "$$out" >&2; \
			exit 1; \
		fi; \
		if ! match_code "$$out" "$$expected"; then \
			echo "FAIL: $$name exited $$rc but output lacked expected code ($$expected)" >&2; \
			echo "$$out" >&2; \
			exit 1; \
		fi; \
		echo "PASS: $$name (exit=$$rc, matched $$expected)"; \
	}; \
	check_fail_any() { \
		name="$$1"; file="$$2"; expected="$$3"; modes="$$4"; \
		echo "==> Negtest $$name"; \
		OLD_IFS=$$IFS; IFS=','; \
		for mode in $$modes; do \
			IFS=$$OLD_IFS; \
			rc=0; out=$$( ./$(BIN) $$mode "$$file" 2>&1 ) || rc=$$?; \
			if [ "$$rc" -ne 0 ] && match_code "$$out" "$$expected"; then \
				echo "PASS: $$name ($$mode exit=$$rc, matched $$expected)"; \
				return 0; \
			fi; \
			IFS=','; \
		done; \
		IFS=$$OLD_IFS; \
		echo "FAIL: $$name did not fail with expected code ($$expected)" >&2; \
		exit 1; \
	}; \
	check_cert_fail() { \
		name="$$1"; file="$$2"; expected="$$3"; \
		echo "==> Negtest $$name"; \
		rc=0; out=$$( ./$(BIN) verify-cert --json "$$file" 2>&1 ) || rc=$$?; \
		if [ "$$rc" -ne 1 ]; then \
			echo "FAIL: $$name expected exit 1, got $$rc" >&2; \
			echo "$$out" >&2; \
			exit 1; \
		fi; \
		if [ -n "$$expected" ] && ! match_code "$$out" "$$expected"; then \
			echo "FAIL: $$name exited 1 but output lacked expected code ($$expected)" >&2; \
			echo "$$out" >&2; \
			exit 1; \
		fi; \
		echo "PASS: $$name (exit=$$rc)"; \
	}; \
	check_fail "01_unit_mismatch_kepler" "./$(BIN) check --json testdata/fail/01_unit_mismatch_kepler.noe" "E_DIM_MISMATCH"; \
	check_fail "02_transcendental_unit" "./$(BIN) check --json testdata/fail/02_transcendental_unit.noe" "E_DIM_NOT_DIMENSIONLESS"; \
	check_fail "03_silent_float_to_rat" "./$(BIN) check --json testdata/fail/03_silent_float_to_rat.noe" "E_TYPE_MISMATCH|E_PROMO_UNCERTIFIED"; \
	check_fail "03b_interval_bool_coerce" "./$(BIN) check --json testdata/fail/03b_interval_bool_coerce.noe" "E_INTERVAL_COERCE"; \
	check_fail "04_refinement_unsound" "./$(BIN) check --json --strict testdata/fail/04_refinement_unsound.noe" "E_VC_REFUTED|E_VC_UNPROVED|UNKNOWN"; \
	check_cert_fail "05_tampered_rup_cert" "testdata/fail/05_tampered_rup_cert.json" ""; \
	check_fail "06_import_cycle" "./$(BIN) check --json testdata/fail/06_import_cycle_a.noe" "E_IMPORT_CYCLE"; \
	check_cert_fail "07_tampered_grobner_cert" "testdata/fail/07_tampered_grobner_cert.json" "E_CERT_INVALID|E_CERT_TAMPERED"; \
	check_cert_fail "08_forged_smt_farkas_cert" "testdata/fail/08_forged_smt_farkas_cert.json" "E_CERT_INVALID|E_CERT_TAMPERED"; \
	check_fail_any "09_non_unitary_quantum" "testdata/fail/09_non_unitary_quantum.noe" "E_UNITARY_VIOLATION|REFUTED|E_VC_REFUTED" "check --json --strict,prove --json,run --json"; \
	check_cert_fail "10_bad_ode_enclosure_cert" "testdata/fail/10_bad_ode_enclosure_cert.json" "E_CERT_INVALID|E_CERT_TAMPERED"; \
	check_fail "11_par_map_mutable_capture" "./$(BIN) check --json testdata/fail/11_par_map_mutable_capture.noe" "E_PAR_MUTABLE_CAPTURE"; \
	check_fail "12_tensor_shape_dim_mismatch" "./$(BIN) check --json testdata/fail/12_tensor_shape_dim_mismatch.noe" "E_SHAPE_MISMATCH|E_DIM_MISMATCH"; \
	check_fail_any "13_pde_cfl_violation" "testdata/fail/13_pde_cfl_violation.noe" "E_CFL_VIOLATION" "check --json --strict,run --json"

bench: build
	go test -bench=. -benchmem ./tests/...
	@echo "==> CLI Benchmarks (real wall-clock timings)"
	@if ./$(BIN) bench --help 2>&1 | grep -q -- '--engine'; then \
		bench_flags="--engine=all --workers=1,4 --runs=3"; \
	else \
		bench_flags="--runs=5"; \
	fi; \
	for f in $(BENCH_DEMOS); do \
		if [ ! -f "$$f" ]; then \
			echo "SKIP: benchmark demo $$f not present yet"; \
			continue; \
		fi; \
		echo "--- $$f ---"; \
		./$(BIN) bench $$bench_flags "$$f"; \
	done

verify:
	./scripts/verify.sh

outsider-recheck:
	./scripts/outsider_recheck.sh

distinct-rado-check:
	./scripts/check_distinct_rado.sh

qwen-baseline:
	./scripts/qwen_baseline.sh

clean:
	rm -rf bin $(CERT_DIR)
