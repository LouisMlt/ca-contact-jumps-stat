#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p reports
if rg -n '\b(sorry|admit|axiom|unsafe)\b' CAFrequency.lean CAFrequency; then
  exit 1
fi
{
  lean --version
  lake --version
  printf 'Mathlib commit '
  git -C .lake/packages/mathlib rev-parse HEAD
  printf 'CA baseline commit '
  git -C .lake/packages/ca_all_ties_followup rev-parse HEAD
  lake build
} 2>&1 | tee reports/build.log
lake env lean audit/Declarations.lean 2>&1 | tee reports/declarations-and-axioms.log
if rg -q 'sorryAx|depends on axioms: .*Lean\.(ofReduceBool|ofNat)' reports/declarations-and-axioms.log; then
  exit 1
fi
