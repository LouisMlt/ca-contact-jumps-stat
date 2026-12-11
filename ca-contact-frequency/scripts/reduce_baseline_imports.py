#!/usr/bin/env python3
"""Narrow the two umbrella imports in a disposable pinned dependency checkout."""

from pathlib import Path
import subprocess

BASELINE = "7e68dcda685b774c8b26d635eadc74e3e00c1a47"
ROOT = Path(__file__).resolve().parents[1]
BASE = ROOT / ".lake/packages/ca_all_ties_followup"
IMPORTS = """import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
"""

def main():
    revision = subprocess.check_output(
        ["git", "-C", str(BASE), "rev-parse", "HEAD"], text=True
    ).strip()
    if revision != BASELINE:
        raise SystemExit(f"Expected pinned checkout {BASELINE}, found {revision}")
    for name in ("FixedLevelAudit.lean", "CAOrderingAllTies.lean"):
        source = subprocess.check_output(["git", "-C", str(BASE), "show", f"HEAD:{name}"], text=True)
        narrowed = source.replace("import Mathlib\n", IMPORTS, 1)
        path = BASE / name
        if path.read_text() not in (source, narrowed):
            raise SystemExit(f"Preserving unexpected edits in {path}")
        path.write_text(narrowed)
    print(f"Reduced only two imports in baseline {BASELINE}")

if __name__ == "__main__":
    main()
