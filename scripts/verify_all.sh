#!/usr/bin/env bash
set -euo pipefail

# Reproducibility script for QLDPCEnergyBarrier (Lean 4 formalization)
# Usage:
#   ./scripts/verify_all.sh                     # Full checks + build + axiom audit + optional external checkers
#   ./scripts/verify_all.sh --skip-build        # Skip lake build (used after CI build step)
#   ./scripts/verify_all.sh --skip-leanchecker  # Skip leanchecker
#   ./scripts/verify_all.sh --require-nanoda    # Fail if leanexport/nanoda_bin are unavailable
#   ./scripts/verify_all.sh --skip-external     # Skip both leanchecker and nanoda

SKIP_BUILD=0
SKIP_LEANCHECKER=0
SKIP_NANODA=0
REQUIRE_NANODA=0
for arg in "$@"; do
  case "$arg" in
    --skip-build) SKIP_BUILD=1 ;;
    --skip-leanchecker) SKIP_LEANCHECKER=1 ;;
    --require-nanoda) REQUIRE_NANODA=1 ;;
    --skip-external) SKIP_LEANCHECKER=1; SKIP_NANODA=1 ;;
    *) echo "Unknown argument: $arg" >&2; exit 2 ;;
  esac
done

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$ROOT_DIR"

echo "=== [1/6] Lean Source Headers, Challenge Caps & Metadata ==="
python3 scripts/check_lean_sources.py

echo "=== [2/6] Spec.lean & Challenge.lean Checksums ==="
EXPECTED_SPEC_SHA="96ba256d986aff9160ec5f1a5d0cf6a671f58aab3fdb4e937db4c455d3680513"
EXPECTED_CHALLENGE_SHA="c820dadc1b983e9c4376afb718f73697671592e5188c88bdac1838aafd09f509"
if command -v sha256sum >/dev/null 2>&1; then
  ACTUAL_SPEC_SHA="$(sha256sum QLDPCEnergyBarrier/Spec.lean | awk '{print $1}')"
  ACTUAL_CHALLENGE_SHA="$(sha256sum Challenge.lean | awk '{print $1}')"
else
  ACTUAL_SPEC_SHA="$(shasum -a 256 QLDPCEnergyBarrier/Spec.lean | awk '{print $1}')"
  ACTUAL_CHALLENGE_SHA="$(shasum -a 256 Challenge.lean | awk '{print $1}')"
fi
echo "Spec.lean SHA-256:      $ACTUAL_SPEC_SHA"
echo "Challenge.lean SHA-256: $ACTUAL_CHALLENGE_SHA"
if [ "$ACTUAL_SPEC_SHA" != "$EXPECTED_SPEC_SHA" ]; then
  echo "ERROR: QLDPCEnergyBarrier/Spec.lean SHA-256 mismatch (expected $EXPECTED_SPEC_SHA)" >&2
  exit 1
fi
if [ "$ACTUAL_CHALLENGE_SHA" != "$EXPECTED_CHALLENGE_SHA" ]; then
  echo "ERROR: Challenge.lean SHA-256 mismatch (expected $EXPECTED_CHALLENGE_SHA)" >&2
  exit 1
fi
echo "PASS: Spec.lean and Challenge.lean digests match expected checksums."

echo "=== [3/6] Checking for sorry, admit, axiom, opaque, implemented_by, unsafe, native_decide ==="
python3 - <<'PY'
import pathlib, re, sys

def strip_lean_comments(src: str) -> str:
    out = []
    i, n, depth = 0, len(src), 0
    while i < n:
        if depth == 0 and src[i:i+2] == "--":
            j = src.find("\n", i)
            if j == -1:
                break
            out.append("\n")
            i = j + 1
        elif src[i:i+2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i:i+2] == "-/":
            depth -= 1
            i += 2
        else:
            if depth == 0:
                out.append(src[i])
            elif src[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)

proof_files = (
    [pathlib.Path("QLDPCEnergyBarrier.lean"), pathlib.Path("Solution.lean")]
    + sorted(pathlib.Path("QLDPCEnergyBarrier").rglob("*.lean"))
)
patterns = [
    r"\bsorry\b",
    r"\badmit\b",
    r"^\s*(?:(?:private|protected|noncomputable|local)\s+)*axiom\b",
    r"^\s*(?:(?:private|protected|noncomputable|local)\s+)*opaque\b",
    r"\bimplemented_by\b",
    r"\bunsafe\b",
    r"\bnative_decide\b",
]
hits = []
for f in proof_files:
    cleaned = strip_lean_comments(f.read_text(encoding="utf-8"))
    for tok in patterns:
        if re.search(tok, cleaned, flags=re.M):
            hits.append((f.as_posix(), tok))

chal_clean = strip_lean_comments(pathlib.Path("Challenge.lean").read_text(encoding="utf-8"))
chal_sorries = re.findall(r"\bsorry\b", chal_clean)
if len(chal_sorries) != 8:
    hits.append(("Challenge.lean", f"expected exactly 8 sorrys, found {len(chal_sorries)}"))
for tok in patterns[1:]:
    if re.search(tok, chal_clean, flags=re.M):
        hits.append(("Challenge.lean", tok))

if hits:
    print("FAIL: forbidden declarations found:", hits, file=sys.stderr)
    sys.exit(1)
print(
    f"PASS: 0 forbidden declarations across {len(proof_files)} proof/library files; "
    f"Challenge.lean has exactly 8 sorrys (8 unproved target theorems) and 0 other forbidden tokens."
)
PY

if [ "$SKIP_BUILD" -eq 0 ]; then
  echo "=== [4/6] Lake Cache & Build ==="
  lake exe cache get || true
  lake build
else
  echo "=== [4/6] Skipping lake build (--skip-build) ==="
fi

echo "=== [5/6] Axiom Audit (all 8 exported theorems) ==="
AXIOM_OUT="$(lake env lean --stdin <<'EOF'
import Solution
#print axioms QLDPCEnergyBarrier.presentation_transfer
#print axioms QLDPCEnergyBarrier.col_weight_two_barrier
#print axioms QLDPCEnergyBarrier.queue_differentiator
#print axioms QLDPCEnergyBarrier.two_sided_expander_properties
#print axioms QLDPCEnergyBarrier.classical_collapse
#print axioms QLDPCEnergyBarrier.hgp_collapse
#print axioms QLDPCEnergyBarrier.cycle_fibre_barrier
#print axioms QLDPCEnergyBarrier.cycle_fibre_corollaries
EOF
)"
echo "$AXIOM_OUT"
python3 - "$AXIOM_OUT" <<'PY'
import re, sys
out = sys.argv[1]
allowed = {"propext", "Classical.choice", "Quot.sound"}
thms = [
    "QLDPCEnergyBarrier.presentation_transfer",
    "QLDPCEnergyBarrier.col_weight_two_barrier",
    "QLDPCEnergyBarrier.queue_differentiator",
    "QLDPCEnergyBarrier.two_sided_expander_properties",
    "QLDPCEnergyBarrier.classical_collapse",
    "QLDPCEnergyBarrier.hgp_collapse",
    "QLDPCEnergyBarrier.cycle_fibre_barrier",
    "QLDPCEnergyBarrier.cycle_fibre_corollaries",
]
for t in thms:
    m = re.search(rf"'{re.escape(t)}' depends on axioms: \[([^\]]*)\]", out)
    if not m:
        m0 = re.search(rf"'{re.escape(t)}' does not depend on any axioms", out)
        if not m0:
            print(f"ERROR: missing axiom line for {t}", file=sys.stderr)
            sys.exit(1)
        continue
    used = {a.strip() for a in m.group(1).split(",") if a.strip()}
    bad = used - allowed
    if bad:
        print(f"ERROR: {t} uses disallowed axioms {sorted(bad)}", file=sys.stderr)
        sys.exit(1)
print("PASS: All 8 exported theorems strictly within [propext, Classical.choice, Quot.sound].")
PY

echo "=== [6/6] Independent Kernel Checkers ==="
if [ "$SKIP_LEANCHECKER" -eq 0 ]; then
  if command -v leanchecker >/dev/null 2>&1 || lake env sh -c 'command -v leanchecker' >/dev/null 2>&1; then
    echo "Running leanchecker --fresh QLDPCEnergyBarrier..."
    lake env leanchecker --fresh QLDPCEnergyBarrier
  else
    echo "INFO: leanchecker not on PATH; skipping C++ replay."
  fi
else
  echo "INFO: skipping leanchecker (--skip-leanchecker)."
fi

if [ "$SKIP_NANODA" -eq 0 ]; then
  if (command -v leanexport >/dev/null 2>&1 || lake env sh -c 'command -v leanexport' >/dev/null 2>&1) && \
     (command -v nanoda_bin >/dev/null 2>&1 || lake env sh -c 'command -v nanoda_bin' >/dev/null 2>&1); then
    TMP_EXPORT="$(mktemp "${TMPDIR:-/tmp}/qldpc_eb.XXXXXX.export")"
    TMP_CFG="$(mktemp "${TMPDIR:-/tmp}/qldpc_eb_nanoda.XXXXXX.json")"
    trap 'rm -f "$TMP_EXPORT" "$TMP_CFG"' EXIT
    lake env leanexport QLDPCEnergyBarrier -- \
      QLDPCEnergyBarrier.presentation_transfer \
      QLDPCEnergyBarrier.col_weight_two_barrier \
      QLDPCEnergyBarrier.queue_differentiator \
      QLDPCEnergyBarrier.two_sided_expander_properties \
      QLDPCEnergyBarrier.classical_collapse \
      QLDPCEnergyBarrier.hgp_collapse \
      QLDPCEnergyBarrier.cycle_fibre_barrier \
      QLDPCEnergyBarrier.cycle_fibre_corollaries > "$TMP_EXPORT"
    cat > "$TMP_CFG" <<EOF
{
  "export_file_path": "$TMP_EXPORT",
  "use_stdin": false,
  "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "print_success_message": true
}
EOF
    lake env nanoda_bin "$TMP_CFG"
  elif [ "$REQUIRE_NANODA" -eq 1 ]; then
    echo "ERROR: leanexport or nanoda_bin unavailable (--require-nanoda)." >&2
    exit 1
  else
    echo "INFO: leanexport / nanoda_bin not on PATH; skipping Rust nanoda replay."
  fi
else
  echo "INFO: skipping Rust nanoda (--skip-external)."
fi

echo "=== ALL VERIFICATION CHECKS PASSED ==="
