#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p reports
{
  for source in CAFrequency/*.lean; do
    target="CAFrequency.$(basename "$source" .lean)"
    lake env leanchecker -v "$target"
    printf 'PASS %s\n' "$target"
  done
} 2>&1 | tee reports/kernel-replay.log
