#!/usr/bin/env bash
set -euo pipefail

# Verify Solution against Challenge using the toolchain's bundled `lake comparator`
# and independent kernels (NanoDa and con-ron) inside bwrap.
# Usage:
#   ./scripts/verify_comparator.sh [--skip-cache]

SKIP_CACHE=0
for arg in "$@"; do
  case "$arg" in
    --skip-cache) SKIP_CACHE=1 ;;
    *) echo "Unknown argument: $arg" >&2; exit 2 ;;
  esac
done

repository_root=$(cd "$(dirname "$0")/.." && pwd)
cd "$repository_root"

for required_command in bwrap lake lean python3; do
  if ! command -v "$required_command" >/dev/null 2>&1; then
    echo "error: $required_command is required to run lake comparator" >&2
    exit 1
  fi
done

toolchain=$(tr -d '[:space:]' < lean-toolchain)
prefix=$(lean --print-prefix)
for tool in lake leanexport leanchecker nanoda_bin con-ron; do
  if [ ! -x "$prefix/bin/$tool" ]; then
    echo "error: toolchain $toolchain does not bundle $tool" >&2
    echo "error: lake comparator requires leanprover/lean4:v4.35.0-rc2 or later" >&2
    exit 1
  fi
done

# Register the toolchain's bundled independent kernels in a temporary config copy
# so the checked-in comparator.json stays free of machine-specific binary paths.
config=$(mktemp "${TMPDIR:-/tmp}/palomar-comparator.XXXXXX")
trap 'rm -f "$config"' EXIT
python3 - comparator.json "$config" "$prefix" <<'PY'
import json
import pathlib
import sys

source, destination, prefix = sys.argv[1:]
try:
    config = json.loads(pathlib.Path(source).read_text(encoding="utf-8"))
except (OSError, UnicodeError, json.JSONDecodeError) as error:
    print(f"error: cannot read valid Comparator config {source}: {error}", file=sys.stderr)
    raise SystemExit(1)
if not isinstance(config, dict):
    print(f"error: {source} must contain one JSON object", file=sys.stderr)
    raise SystemExit(1)
if "external_kernels" in config:
    print(f"error: {source}: external_kernels is not allowed in checked-in comparator.json", file=sys.stderr)
    raise SystemExit(1)
config.pop("enable_nanoda", None)
config["external_kernels"] = {
    "nanoda": [f"{prefix}/bin/nanoda_bin"],
    "con-ron": [f"{prefix}/bin/con-ron"],
}
pathlib.Path(destination).write_text(json.dumps(config, indent=2) + "\n", encoding="utf-8")
PY

if [ "$SKIP_CACHE" -eq 0 ]; then
  lake exe cache get || true
fi
lake comparator --config "$config"
