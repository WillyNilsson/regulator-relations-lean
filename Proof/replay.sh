#!/usr/bin/env bash
# Complete source build, exact dependency audit, and serialized local kernel checks.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}
cached=0
fresh=none
for arg in "$@"; do
  case "$arg" in
    --cached) cached=1 ;;
    --fresh-padic) if [[ "$fresh" != all ]]; then fresh=padic; fi ;;
    --fresh-all) fresh=all ;;
    *) echo "Unknown argument: $arg" >&2; exit 2 ;;
  esac
done
lean --version
lake --version
python3 -B check.py
f=$(mktemp)
owned_cache=""
cleanup() {
  rm -f -- "$f"
  if [[ -n "$owned_cache" ]]; then rm -rf -- "$owned_cache"; fi
}
trap cleanup EXIT
mapfile -t libs < mathlib.list
if [[ "$cached" == 0 ]]; then
  if [[ -z "${MATHLIB_CACHE_DIR:-}" ]]; then
    owned_cache=$(mktemp -d -t regulator-mathlib-cache.XXXXXXXX)
    export MATHLIB_CACHE_DIR="$owned_cache"
  fi
  lake exe cache get "${libs[@]}"
fi
phase_started=$SECONDS
lake build
echo "Source build passed: $((SECONDS-phase_started)) seconds"
lake env lean RegulatorIdealTarget.lean | tee "$f"
python3 -B check.py "$f"
if [[ -n "${REGULATOR_TARGET_REPORT:-}" ]]; then
  cp -- "$f" "$REGULATOR_TARGET_REPORT"
fi
if [[ "$fresh" == all ]]; then
  lake env leanchecker --fresh -v RegulatorIdealTarget
  echo "Complete fresh-import kernel replay passed: RegulatorIdealTarget"
else
  modules=(Regulators FixedCounts Scaled Fields Closed Prices ResiduePairs Extended LocalLogs Transport RegulatorTarget PadicNonvanishing PadicOnlyTarget RegulatorAuditTarget WeightedRelationIdeal RegulatorRelationIdeal NormalizedRelationIdeal ClosedRelationIdeal RegulatorIdealTarget)
  for module in "${modules[@]}"; do
    phase_started=$SECONDS
    echo "Kernel command: lake env leanchecker -v $module"
    lake env leanchecker -v "$module"
    echo "Local kernel replay passed: $module $((SECONDS-phase_started)) seconds"
  done
  echo "All 19 local modules passed ordinary kernel replay against their compiled imports."
  if [[ "$fresh" == padic ]]; then
    lake env leanchecker --fresh -v PadicOnlyTarget
    echo "Reduced fresh-import kernel replay passed: PadicOnlyTarget"
  fi
fi
sha256sum *.lean Upstream.sha256 lean-toolchain lake-manifest.json lakefile.toml
