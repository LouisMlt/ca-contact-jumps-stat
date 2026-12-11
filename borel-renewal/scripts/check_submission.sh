#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p reports
if rg -n '\b(sorry|admit|axiom|unsafe)\b' BorelRenewal.lean BorelRenewal; then
  exit 1
fi
{
  lean --version
  lake --version
  printf 'Mathlib commit '
  git -C .lake/packages/mathlib rev-parse HEAD
  lake build
} 2>&1 | tee reports/build.log
lake env lean audit/Declarations.lean 2>&1 | tee reports/declarations-and-axioms.log
