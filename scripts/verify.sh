#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
project_root="$(pwd)"
log_dir="$project_root/reports/ci"
mkdir -p "$log_dir"

toolchain_bin="$(cd borel-renewal && lean --print-prefix)/bin"
(cd borel-renewal && lean --version) | tee "$log_dir/lean-version.log"
(cd borel-renewal && lake --version) | tee "$log_dir/lake-version.log"
python3 scripts/verification_dependencies.py | tee "$log_dir/dependency-pins.log"

if rg -n '\b(sorry|admit|sorryAx|native_decide)\b|^[[:space:]]*((private|public|protected)[[:space:]]+)*(axiom|unsafe)[[:space:]]' \
    borel-renewal/BorelRenewal{,.lean} ca-contact-frequency/CAFrequency{,.lean} \
    ca-contact-frequency/PaperIII{,.lean} borel-renewal/audit ca-contact-frequency/audit; then
  exit 1
fi

run_audit() {
  local source_file="$1" reference="$2"
  shift 2
  local output="$log_dir/$(basename "$PWD")-$(basename "$source_file" .lean)"
  if ! lake env lean --json "$@" "$source_file" >"$output.jsonl" 2>"$output.stderr.log"; then
    cat "$output.jsonl" "$output.stderr.log"
    return 1
  fi
  python3 "$project_root/scripts/check_audit_report.py" "$source_file" "$reference" "$output.jsonl" \
    2>&1 | tee "$output.log"
}

run_build() {
  lake build 2>&1 | tee "$log_dir/$(basename "$PWD")-build.log"
}

replay_library() {
  local library="$1" source
  local modules=()
  for source in "$library"/*.lean; do
    modules+=("$library.$(basename "$source" .lean)")
  done
  lake env bash -e -c 'checker="$1"; shift; for module; do "$checker" -v "$module"; done' \
    _ "$toolchain_bin/leanchecker" "${modules[@]}" \
    2>&1 | tee "$log_dir/$library-kernel-replay.log"
}

(
  cd borel-renewal
  run_build
  run_audit audit/Declarations.lean reports/declarations-and-axioms.log
  run_audit audit/LocalMargins.lean reports/local-margin-declarations.log
  replay_library BorelRenewal
)
(
  cd ca-contact-frequency
  run_build
  run_audit audit/AnalyticPremises.lean reports/analytic-premise-declarations.log
  run_audit audit/CAWindowAlignment.lean reports/ca-window-alignment-declarations.log
  run_audit audit/ClusterStatistics.lean reports/cluster-statistics-declarations.log
  run_audit audit/Conservation.lean reports/conservation-declarations.log
  run_audit audit/Declarations.lean reports/declarations-and-axioms.log
  run_audit audit/FaceDiscrepancy.lean reports/face-discrepancy-declarations.log
  run_audit audit/GuardMoments.lean reports/guard-moment-declarations.log
  run_audit audit/JumpFrequencies.lean reports/jump-frequencies-declarations.log
  run_audit audit/LocalTransference.lean reports/local-transference-declarations.log
  run_audit audit/QuantitativeDensity.lean reports/quantitative-density-declarations.log
  run_audit audit/Reversal.lean reports/reversal-declarations.log
  run_audit audit/UnweightedSieve.lean reports/unweighted-sieve-declarations.log
  run_audit audit/WindowComparison.lean reports/window-comparison-declarations.log
  replay_library CAFrequency
  run_audit audit/PaperIII.lean reports/paper-iii-declarations.log
  replay_library PaperIII
  export LEAN_PATH="$project_root/borel-renewal/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
  mkdir -p .lake/build/lib/lean/audit
  run_audit audit/FixedWindowPG.lean reports/fixed-window-pg-declarations.log \
    -o .lake/build/lib/lean/audit/FixedWindowPG.olean
  lake env "$toolchain_bin/leanchecker" -v audit.FixedWindowPG 2>&1 | tee "$log_dir/cross-project-kernel-replay.log"
  run_audit audit/PaperIIIModel.lean reports/paper-iii-model-declarations.log \
    -o .lake/build/lib/lean/audit/PaperIIIModel.olean
  lake env "$toolchain_bin/leanchecker" -v audit.PaperIIIModel 2>&1 | tee "$log_dir/paper-iii-model-kernel-replay.log"
  run_audit audit/PaperIIIStatistics.lean reports/paper-iii-statistics-declarations.log \
    -o .lake/build/lib/lean/audit/PaperIIIStatistics.olean
  lake env "$toolchain_bin/leanchecker" -v audit.PaperIIIStatistics 2>&1 | tee "$log_dir/paper-iii-statistics-kernel-replay.log"
  run_audit audit/PaperIIINearCritical.lean reports/paper-iii-near-critical-declarations.log \
    -o .lake/build/lib/lean/audit/PaperIIINearCritical.olean
  lake env "$toolchain_bin/leanchecker" -v audit.PaperIIINearCritical 2>&1 | tee "$log_dir/paper-iii-near-critical-kernel-replay.log"
)
python3 scripts/verification_dependencies.py | tee "$log_dir/final-dependency-pins.log"
git diff --exit-code HEAD -- '*.lean' '**/lean-toolchain' '**/lake-manifest.json' '**/lakefile.toml'
printf 'PASS: both builds, published statement and axiom audits, and kernel replay\n'
