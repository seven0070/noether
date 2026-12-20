#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "${SCRIPT_DIR}/.." && pwd)"
BENCH_DIR="${REPO_ROOT}/benchmarks"
CNF_DIR="${BENCH_DIR}/cnf"
NOETHER_BIN="${REPO_ROOT}/bin/noether"
VERIFY_BIN="${REPO_ROOT}/bin/noether-verify"
MAX_DRAT_BYTES=$((10 * 1024 * 1024)) # 10 MiB cap per exported DRAT file

mkdir -p "${CNF_DIR}"

if [[ ! -x "${NOETHER_BIN}" ]]; then
  echo "Building bin/noether (CGO_ENABLED=0)..."
  (cd "${REPO_ROOT}" && CGO_ENABLED=0 go build -o "${NOETHER_BIN}" ./cmd/noether)
fi
if [[ ! -x "${VERIFY_BIN}" ]]; then
  echo "Building bin/noether-verify (CGO_ENABLED=0)..."
  (cd "${REPO_ROOT}" && CGO_ENABLED=0 go build -o "${VERIFY_BIN}" ./cmd/noether-verify)
fi

echo "=== NOETHER v3.0 SAT/CnC Benchmark Runner ==="
echo "Timestamp (UTC): $(date -u +%Y-%m-%dT%H:%M:%SZ)"
echo "Host: $(uname -a)"
if [[ -r /proc/cpuinfo ]]; then
  echo "CPU: $(grep -m1 '^model name' /proc/cpuinfo | cut -d: -f2- | sed 's/^ *//')"
fi
echo "nproc: $(nproc)"
echo "Go: $(go version)"
echo ""
echo "=== External Solvers / Verifiers Check ==="
EXT_TOOLS=(cadical kissat minisat drat-trim cake_lpr z3 cvc5)
PRESENT_TOOLS=()
ABSENT_TOOLS=()
for tool in "${EXT_TOOLS[@]}"; do
  if path="$(command -v "${tool}" 2>/dev/null)"; then
    echo "  [present] ${tool} -> ${path}"
    PRESENT_TOOLS+=("${tool}")
  else
    echo "  [absent]  ${tool}"
    ABSENT_TOOLS+=("${tool}")
  fi
done
echo ""

echo "=== [1/4] Exporting DIMACS CNF benchmarks to benchmarks/cnf/ ==="
rm -f "${CNF_DIR}"/*.cnf "${CNF_DIR}"/*.drat

export_cnf() {
  local out="${CNF_DIR}/$1"
  shift
  "${NOETHER_BIN}" export-cnf "$@" --out="${out}"
}

export_cnf php_4_3.cnf             --kind=php --n=4 --m=3
export_cnf php_5_4.cnf             --kind=php --n=5 --m=4
export_cnf php_6_5.cnf             --kind=php --n=6 --m=5
export_cnf php_7_6.cnf             --kind=php --n=7 --m=6

export_cnf ramsey_3_3_k5.cnf       --kind=ramsey --n=5 --r=3 --s=3
export_cnf ramsey_3_3_k6.cnf       --kind=ramsey --n=6 --r=3 --s=3
export_cnf ramsey_3_4_k8.cnf       --kind=ramsey --n=8 --r=3 --s=4
export_cnf ramsey_3_4_k9.cnf       --kind=ramsey --n=9 --r=3 --s=4

export_cnf schur_s2_n4.cnf         --kind=schur --n=4 --colors=2
export_cnf schur_s2_n5.cnf         --kind=schur --n=5 --colors=2
export_cnf schur_s3_n13.cnf        --kind=schur --n=13 --colors=3
export_cnf schur_s3_n14.cnf        --kind=schur --n=14 --colors=3

export_cnf vdw_2_3_n8.cnf          --kind=vdw --n=8 --colors=2 --k=3
export_cnf vdw_2_3_n9.cnf          --kind=vdw --n=9 --colors=2 --k=3
export_cnf vdw_2_3_4_n17.cnf       --kind=vdw_asym --n=17 --ks=3,4
export_cnf vdw_2_3_4_n18.cnf       --kind=vdw_asym --n=18 --ks=3,4
export_cnf vdw_2_3_6_n31.cnf       --kind=vdw_asym --n=31 --ks=3,6
export_cnf vdw_2_3_6_n32.cnf       --kind=vdw_asym --n=32 --ks=3,6
export_cnf vdw_2_4_4_n34.cnf       --kind=vdw_asym --n=34 --ks=4,4
export_cnf vdw_2_4_4_n35.cnf       --kind=vdw_asym --n=35 --ks=4,4

export_cnf wr3_1_1_1_0_n24.cnf     --kind=rado --n=24 --colors=3 --a=1 --b=1 --c=1 --d=0 --distinct
export_cnf wr3_1_2_3_0_n29.cnf     --kind=rado --n=29 --colors=3 --a=1 --b=2 --c=3 --d=0 --distinct
export_cnf wr3_1_1_1_10_n152.cnf   --kind=rado --n=152 --colors=3 --a=1 --b=1 --c=1 --d=10 --distinct

echo ""
echo "=== [2/4] Running live v2 vs v3-glucose vs v3-luby vs v3-cnc benchmark suite ==="
(
  cd "${REPO_ROOT}"
  NOETHER_RUN_BENCH=1 \
  NOETHER_BENCH_OUT_DIR="${BENCH_DIR}" \
  NOETHER_BENCH_TIMEOUT_SEC="${NOETHER_BENCH_TIMEOUT_SEC:-20}" \
  CGO_ENABLED=0 \
  go test -v -count=1 -timeout 15m -run '^TestSATBenchmarkSuite$' ./benchmarks/...
)

echo ""
echo "=== [3/4] Exporting & cross-checking representative DRAT proofs with bin/noether-verify ==="
REP_UNSAT=(
  php_5_4
  ramsey_3_3_k6
  ramsey_3_4_k9
  schur_s3_n14
  vdw_2_3_n9
  wr3_1_1_1_0_n24
)

for name in "${REP_UNSAT[@]}"; do
  cnf="${CNF_DIR}/${name}.cnf"
  drat_file="${CNF_DIR}/${name}.drat"
  if "${NOETHER_BIN}" solve-dimacs --mode=v3 --restart=glucose --timeout=20 --drat="${drat_file}" "${cnf}"; then
    size_bytes=$(wc -c < "${drat_file}")
    if (( size_bytes > MAX_DRAT_BYTES )); then
      echo "  [skip-large] ${name}.drat is ${size_bytes} bytes (> ${MAX_DRAT_BYTES} cap); cross-checking before removing..."
      "${VERIFY_BIN}" --dimacs "${cnf}" --drat "${drat_file}"
      rm -f "${drat_file}"
    else
      echo "  [verify] ${name}.cnf + ${name}.drat (${size_bytes} bytes)"
      "${VERIFY_BIN}" --dimacs "${cnf}" --drat "${drat_file}"
    fi
  else
    echo "  [skip-timeout] ${name} did not finish within 20s in solve-dimacs"
    rm -f "${drat_file}"
  fi
done

echo ""
echo "=== [4/4] Optional external solver / verifier cross-check ==="
if (( ${#PRESENT_TOOLS[@]} == 0 )); then
  echo "No external solvers/verifiers installed (absent: ${ABSENT_TOOLS[*]})."
  echo "External researchers can cross-check exported files in benchmarks/cnf/ with e.g.:"
  echo "  cadical benchmarks/cnf/php_5_4.cnf /tmp/php_5_4.drat && drat-trim benchmarks/cnf/php_5_4.cnf /tmp/php_5_4.drat"
  echo "  kissat  benchmarks/cnf/ramsey_3_4_k9.cnf /tmp/r34.drat && drat-trim benchmarks/cnf/ramsey_3_4_k9.cnf /tmp/r34.drat"
else
  for name in "${REP_UNSAT[@]}"; do
    cnf="${CNF_DIR}/${name}.cnf"
    drat_file="${CNF_DIR}/${name}.drat"
    for solver in cadical kissat minisat; do
      if command -v "${solver}" >/dev/null 2>&1; then
        echo "  [ext-solve] ${solver} ${name}.cnf"
        "${solver}" "${cnf}" || true
      fi
    done
    if [[ -f "${drat_file}" ]] && command -v drat-trim >/dev/null 2>&1; then
      echo "  [ext-verify] drat-trim ${name}.cnf ${name}.drat"
      drat-trim "${cnf}" "${drat_file}"
    fi
  done
  if (( ${#ABSENT_TOOLS[@]} > 0 )); then
    echo "Absent external tools (skipped): ${ABSENT_TOOLS[*]}"
  fi
fi

echo ""
echo "=== Benchmark Artifacts ==="
ls -lh "${BENCH_DIR}/results.csv" "${BENCH_DIR}/results.json"
du -sh "${BENCH_DIR}" "${CNF_DIR}"
echo "Done."
