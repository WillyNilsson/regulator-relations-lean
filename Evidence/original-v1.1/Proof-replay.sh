#!/usr/bin/env bash
# Run from a fresh private extraction. Use --cached only with matching dependencies.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-3}
lean --version
lake --version
python3 -B check.py
mapfile -t libs < mathlib.list
if [[ "${1:-}" != "--cached" ]]; then lake exe cache get "${libs[@]}"; fi
lake build
f=$(mktemp)
trap 'rm -f -- "$f"' EXIT
lake env lean RegulatorTarget.lean | tee "$f"
python3 -B check.py "$f"
lake env leanchecker --fresh -v RegulatorTarget
echo "Fresh kernel replay passed for the target with all its imports."
sha256sum *.lean Upstream.sha256 lean-toolchain lake-manifest.json lakefile.toml
