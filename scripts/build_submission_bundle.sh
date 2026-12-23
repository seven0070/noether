#!/usr/bin/env bash
# Builds a reproducible Zenodo / arXiv companion submission tarball for the
# 3-color distinct-variable Rado manuscript D_3(k) = R(x + 2y = kz, 3; distinct).
set -euo pipefail

ROOT="$(cd "$(dirname "$0")/.." && pwd)"
VERSION="${1:-v4.0.0}"
OUT_DIR="${OUT_DIR:-/tmp/noether-rado-d3-${VERSION}}"
TARBALL="${OUT_DIR}.tar.gz"
NOETHER="${ROOT}/bin/noether"

if [[ ! -x "${NOETHER}" ]]; then
  echo "Building bin/noether..."
  (env -C "${ROOT}" CGO_ENABLED=0 go build -o bin/noether ./cmd/noether)
fi

rm -rf "${OUT_DIR}" "${TARBALL}"
mkdir -p "${OUT_DIR}/paper" "${OUT_DIR}/proofs" "${OUT_DIR}/lean" "${OUT_DIR}/docs" "${OUT_DIR}/benchmarks"

cp "${ROOT}/paper/distinct_rado_x2y.md" "${OUT_DIR}/paper/"
cp "${ROOT}/paper/noether_paper.md" "${OUT_DIR}/paper/"
cp "${ROOT}/paper/noether_paper.tex" "${OUT_DIR}/paper/"
cp "${ROOT}/.zenodo.json" "${OUT_DIR}/"
cp "${ROOT}/discoveries/autonomous/RESULTS.md" "${OUT_DIR}/docs/"
cp "${ROOT}/discoveries/autonomous/LITERATURE.md" "${OUT_DIR}/docs/"
cp "${ROOT}/discoveries/autonomous/STRUCTURE.md" "${OUT_DIR}/docs/"
cp "${ROOT}/discoveries/autonomous/results.json" "${OUT_DIR}/docs/"
cp "${ROOT}/discoveries/autonomous/literature.json" "${OUT_DIR}/docs/"
cp "${ROOT}/docs/MATURITY.md" "${OUT_DIR}/docs/"
cp "${ROOT}/docs/OUTSIDER.md" "${OUT_DIR}/docs/"
cp "${ROOT}/docs/TCB_AUDIT.md" "${OUT_DIR}/docs/"
cp "${ROOT}/benchmarks/ORACLE_RESULTS.md" "${OUT_DIR}/benchmarks/"
cp "${ROOT}/benchmarks/oracle_results.json" "${OUT_DIR}/benchmarks/"

cp "${ROOT}/discoveries/autonomous/proofs/"*.cnf "${OUT_DIR}/proofs/"
cp "${ROOT}/discoveries/autonomous/proofs/"*.drat "${OUT_DIR}/proofs/"
cp "${ROOT}/discoveries/autonomous/proofs/"*.model.json "${OUT_DIR}/proofs/"

# Export independently verified standalone Lean 4 witness theorems for all 7 finite cases.
for pair in "1:57" "2:23" "3:28" "5:84" "6:87" "7:182" "8:785"; do
  k="${pair%%:*}"
  n="${pair##*:}"
  "${NOETHER}" oracle export-lean \
    --model "${ROOT}/discoveries/autonomous/proofs/family-3color-x-2y-${k}z_n${n}.model.json" \
    --n "${n}" --colors 3 --eq "1,2,${k},0" --distinct=true \
    --name "d3_k${k}_n${n}" \
    --out "${OUT_DIR}/lean/d3_k${k}_n${n}.lean"
done

cat > "${OUT_DIR}/README.md" <<EOF
# Certified Candidate 3-Color Distinct-Variable Rado Numbers — Artifact (${VERSION})

This self-contained archive accompanies \`paper/distinct_rado_x2y.md\`:
**Exact Three-Color Distinct-Variable Rado Numbers for \$x + 2y = kz\$**.

> **Honesty notice:** All finite values below are **certified computational candidates**
> whose proofs are verified by \`internal/drat\`, \`bin/noether-verify\`, and \`drat-trim\`.
> Novelty is **unconfirmed** pending review by independent mathematicians.

| \$k\$ | Candidate \$D_3(k)\$ | SAT Lower Bound | UNSAT Proof | Lean 4 Export |
|---:|---:|---|---|---|
| 1 | 58 | \`proofs/family-3color-x-2y-1z_n57.model.json\` | \`proofs/family-3color-x-2y-1z_n58.drat\` | \`lean/d3_k1_n57.lean\` |
| 2 | 24 | \`proofs/family-3color-x-2y-2z_n23.model.json\` | \`proofs/family-3color-x-2y-2z_n24.drat\` | \`lean/d3_k2_n23.lean\` |
| 3 | 29 | \`proofs/family-3color-x-2y-3z_n28.model.json\` | \`proofs/family-3color-x-2y-3z_n29.drat\` | \`lean/d3_k3_n28.lean\` |
| 5 | 85 | \`proofs/family-3color-x-2y-5z_n84.model.json\` | \`proofs/family-3color-x-2y-5z_n85.drat\` | \`lean/d3_k5_n84.lean\` |
| 6 | 88 | \`proofs/family-3color-x-2y-6z_n87.model.json\` | \`proofs/family-3color-x-2y-6z_n88.drat\` | \`lean/d3_k6_n87.lean\` |
| 7 | 183 | \`proofs/family-3color-x-2y-7z_n182.model.json\` | \`proofs/family-3color-x-2y-7z_n183.drat\` | \`lean/d3_k7_n182.lean\` |
| 8 | 786 | \`proofs/family-3color-x-2y-8z_n785.model.json\` | \`proofs/family-3color-x-2y-8z_n786.drat\` | \`lean/d3_k8_n785.lean\` |

## Independent Verification
\`\`\`bash
sha256sum -c SHA256SUMS.txt
for f in proofs/*.drat; do drat-trim "\${f%.drat}.cnf" "\$f"; done
\`\`\`
EOF

(cd "${OUT_DIR}" && find . -type f ! -name SHA256SUMS.txt | LC_ALL=C sort | xargs sha256sum > SHA256SUMS.txt)
tar -C "$(dirname "${OUT_DIR}")" -czf "${TARBALL}" "$(basename "${OUT_DIR}")"
echo "BUNDLE READY: ${TARBALL} ($(du -h "${TARBALL}" | cut -f1))"
sha256sum "${TARBALL}"
