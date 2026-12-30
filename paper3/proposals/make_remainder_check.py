#!/usr/bin/env python3
"""Reproduce the clean-pair remainder table in Appendix B / REMAINDER_NOTE.md."""
import importlib.util
import math
from pathlib import Path

import mpmath as mp

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("mf", ROOT / "scripts" / "make_figure2.py")
mf = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mf)


def main():
    mp.mp.dps = 60
    states = mf.build_states(1_000_000)
    X = [mp.exp(mp.sqrt(s["u"])) for s in states]
    rho = [s["rho"] for s in states]

    def K_of_u(u):
        return 1 - mp.mpf("0.5") / mp.sqrt(u) + mp.mpf("0.5") / u

    def Kp(p):
        return K_of_u(mp.log(p))

    def Kt(t):
        return K_of_u(mp.log(t))

    by_k = {}
    for k in (1, 2, 3):
        Y = [r**k for r in rho]
        rows = []
        for j in range(1, len(states) - 1):
            if states[j]["b"] != 1 or states[j + 1]["b"] != 1:
                continue
            p, q = states[j]["prime"], states[j + 1]["prime"]
            if p <= 0 or q <= 0 or q <= p:
                continue
            L = mp.log(p)
            h = q - p
            if h > 5 * L:
                continue
            sp = (Y[j] - Y[j - 1]) / (X[j] - X[j - 1])
            sq = (Y[j + 1] - Y[j]) / (X[j + 1] - X[j])
            R = (p / L) * mp.log(sq / sp) - (Kp(p) - mp.mpf(h) / L)
            C1 = mp.mpf(k) / L - mp.mpf(h) / (L * L)
            t0 = states[j - 1]["t"]
            Ct = (mp.mpf(p) / t0) * Kt(t0) - Kp(p)
            rows.append(dict(p=p, L=float(L), R=float(R), C1=float(C1),
                             R1=float(R - C1), R2=float(R - C1 - Ct)))
        by_k[k] = rows

    def rms(vals):
        return math.sqrt(sum(v * v for v in vals) / len(vals))

    rows = by_k[1]
    print(f"clean pairs with h <= 5 log p (k=1 table): {len(rows)}")
    print("p range        pairs      RMS R     RMS C1    RMS(R-C1)  RMS(R-C1-Ct)  RMS(L/p)")
    for lo, hi in [(0, 1e2), (1e2, 1e3), (1e3, 1e4), (1e4, 1e5), (1e5, 1e6)]:
        sub = [r for r in rows if lo <= r["p"] < hi]
        if not sub:
            continue
        print(f"{lo:8.0f}-{hi:<8.0f} {len(sub):7d}"
              f" {rms([r['R'] for r in sub]):10.4g}"
              f" {rms([r['C1'] for r in sub]):10.4g}"
              f" {rms([r['R1'] for r in sub]):11.4g}"
              f" {rms([r['R2'] for r in sub]):13.4g}"
              f" {rms([r['L']/r['p'] for r in sub]):9.4g}")
    print("aggregate p >= 10^4:")
    for k in (1, 2, 3):
        sub = [r for r in by_k[k] if r["p"] >= 10_000]
        print(f"k={k} n={len(sub)} RMS(R)={rms([r['R'] for r in sub]):.6g} "
              f"RMS(R-C1-Ct)={rms([r['R2'] for r in sub]):.6g} "
              f"RMS(L/p)={rms([r['L']/r['p'] for r in sub]):.6g}")


if __name__ == "__main__":
    main()
