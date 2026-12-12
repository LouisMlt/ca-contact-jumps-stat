#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
project_root="$(pwd)"
verification_tmp="$(mktemp -d)"
trap 'rm -rf "$verification_tmp"' EXIT

lean --version
lake --version
printf 'Mathlib %s\n' "$(git -C ca-contact-frequency/.lake/packages/mathlib rev-parse HEAD)"
printf 'CA baseline %s\n' "$(git -C ca-contact-frequency/.lake/packages/ca_all_ties_followup rev-parse HEAD)"

if rg -n '\b(sorry|admit|sorryAx)\b|^[[:space:]]*(axiom|unsafe)[[:space:]]' \
    borel-renewal/BorelRenewal{,.lean} ca-contact-frequency/CAFrequency{,.lean} \
    borel-renewal/audit ca-contact-frequency/audit; then
  exit 1
fi

run_audit() {
  local source_file="$1"
  local output_file="$verification_tmp/$(basename "$source_file").log"
  if ! lake env lean "$source_file" >"$output_file" 2>&1; then
    cat "$output_file"
    return 1
  fi
  python3 - "$output_file" "$source_file" <<'PY'
import re
import sys
from pathlib import Path

output = Path(sys.argv[1]).read_text()
lists = re.findall(r"depends on axioms: \[([^\]]*)\]", output)
if not lists:
    raise SystemExit(f"{sys.argv[2]} did not report kernel axioms")
axioms = {name.strip() for names in lists for name in names.split(",") if name.strip()}
unexpected = axioms - {"propext", "Classical.choice", "Quot.sound"}
if unexpected or "sorryAx" in output:
    raise SystemExit(f"{sys.argv[2]} has unexpected axioms: {sorted(unexpected)}")
print(f"{sys.argv[2]} passed ({len(lists)} dependency reports)")
PY
}

run_build() {
  if ! lake build >"$verification_tmp/build.log" 2>&1; then
    cat "$verification_tmp/build.log"
    return 1
  fi
  tail -n 1 "$verification_tmp/build.log"
}

(
  cd borel-renewal
  run_build
  for source_file in audit/*.lean; do
    run_audit "$source_file"
  done
  lake env leanchecker -v BorelRenewal.CylinderLaw
  lake env leanchecker -v BorelRenewal.LocalPatterns
)
(
  cd ca-contact-frequency
  run_build
  for source_file in audit/*.lean; do
    if [[ "$source_file" != audit/FixedWindowPG.lean ]]; then
      run_audit "$source_file"
    fi
  done
  for target in CAThresholdScales CAFaceDiscrepancy PrimePairSingularSeries CAClusterStatistics CAReversal CAUnweightedSieve GuardMoments CAGuardTransfer; do
    lake env leanchecker -v "CAFrequency.$target"
  done
  export LEAN_PATH="$project_root/borel-renewal/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
  run_audit audit/FixedWindowPG.lean
)
