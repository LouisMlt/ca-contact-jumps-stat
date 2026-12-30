#!/usr/bin/env python3
"""Reproduce the finite-prefix CA computations and Figure 2 of Paper III.

The script generates classical prime-power thresholds through the cutoffs
z <= 10^4, 3*10^4, 10^5 using exact integer prime-power events and arbitrary
precision arithmetic (mpmath).  It computes the finite-prefix upper hulls for
the power, A_1(1,1/2), Q_1(1,2), P_1 and P_2 families, checks that the
60-digit and 80-digit runs agree, and writes the black-and-white Figure 2.
"""
import json
import math
from pathlib import Path

import mpmath as mp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parents[1]
CUTOFFS = [10_000, 30_000, 100_000]



def primes_upto(n: int):
    sieve = bytearray(b"\x01") * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i:n + 1:i] = b"\x00" * (((n - i * i) // i) + 1)
    return [i for i, v in enumerate(sieve) if v]


def F_threshold(p: int, b: int):
    """Classical threshold F(p,b) = log(1 + 1/(p+...+p^b))/log p."""
    S = sum(p ** j for j in range(1, b + 1))
    return mp.log(1 + mp.mpf(1) / S) / mp.log(p)


def phi(z):
    """phi(z) = log(1 + 1/z)/log z."""
    return mp.log(1 + 1 / z) / mp.log(z)


def solve_phi_inverse(t):
    """Return the unique z > 1 with phi(z) = t (bisection)."""
    lo, hi = mp.mpf("1.0000001"), mp.mpf("2")
    while phi(hi) > t:
        hi *= 2
    for _ in range(280):
        mid = (lo + hi) / 2
        if phi(mid) > t:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def build_states(Z: int):
    """Complete CA tail states with edge coordinate z <= Z, including reference."""
    primes = primes_upto(Z)
    primes_hi = primes_upto(int(math.sqrt(2 * Z)) + 50)
    phiZ = phi(mp.mpf(Z))
    zref = solve_phi_inverse(mp.mpf(1) / 30)  # threshold epsilon = 1/30 at a_1=55440

    events = []  # (z, prime, exponent b)
    # simple first-prime events after the reference and with coordinate <= Z
    for q in primes:
        if q > zref and q <= Z:
            events.append((mp.mpf(q), q, 1))
    # higher-power events (p,b), b >= 2
    for p in primes_hi:
        b = 2
        while True:
            t = F_threshold(p, b)
            if t < phiZ:
                break
            z = solve_phi_inverse(t)
            if z > zref:
                events.append((z, p, b))
            b += 1
            if b > 500:
                break
    events.sort(key=lambda x: x[0])

    # reference state n_* = 55440 = 2^4 * 3^2 * 5 * 7 * 11
    rho0 = mp.mpf(1)
    for p, e in [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1)]:
        rho0 *= sum(mp.power(p, -j) for j in range(e + 1))
    t = mp.log(55440)
    R = mp.log(rho0)

    states = [{"t": t, "R": R, "u": mp.log(t), "rho": rho0, "prime": 0, "b": 0, "z": mp.mpf(0)}]
    for z, p, b in events:
        t += mp.log(p)
        S = sum(p ** j for j in range(1, b + 1))
        R += mp.log(1 + mp.mpf(1) / S)
        states.append({"t": t, "R": R, "u": mp.log(t), "rho": mp.exp(R), "prime": p, "b": b, "z": z})
    return states


def upper_hull(X, Y):
    """Indices of the upper concave hull, using exact sign cross-multiplication."""
    hull = []
    for k in range(len(X)):
        while len(hull) >= 2:
            i, j = hull[-2], hull[-1]
            # remove j when slope(i,j) <= slope(j,k)
            if (Y[j] - Y[i]) * (X[k] - X[j]) <= (Y[k] - Y[j]) * (X[j] - X[i]):
                hull.pop()
            else:
                break
        hull.append(k)
    return hull


def candidate_indices(states, family: str):
    X, Y = [], []
    for s in states:
        t, u, rho, R = s["t"], s["u"], s["rho"], s["R"]
        if family == "Power":
            X.append(mp.sqrt(t)); Y.append(rho)
        elif family == "A1":
            X.append(mp.exp(mp.sqrt(u))); Y.append(rho)
        elif family == "Q1":
            X.append(mp.exp(mp.log(u) ** 2)); Y.append(rho)
        elif family == "P1":
            X.append(u); Y.append(rho)
        elif family == "P2":
            X.append(u * u); Y.append(mp.exp(2 * R))
        else:
            raise ValueError(family)
    hull = upper_hull(X, Y)
    if family in ("P1", "P2"):
        cand = []
        for pos, idx in enumerate(hull):
            if idx == 0:
                continue
            prev = hull[pos - 1]
            A = (Y[idx] - Y[prev]) / (X[idx] - X[prev])
            if A >= Y[idx] / X[idx]:  # nonpositive intercept test
                cand.append(idx)
        return cand
    return [i for i in hull if i > 0]


def jump_sizes(states, cand):
    jumps = []
    for a, b in zip(cand, cand[1:]):
        primes = {states[k]["prime"] for k in range(a + 1, b + 1) if states[k]["prime"]}
        jumps.append(len(primes))
    return jumps


def records(states):
    rec = [0]
    best = states[0]["rho"] / states[0]["u"]
    for i in range(1, len(states)):
        G = states[i]["rho"] / states[i]["u"]
        if G > best:
            rec.append(i)
            best = G
    return rec


def compute(sig: int = 80):
    mp.mp.dps = sig
    out = {}
    for Z in CUTOFFS:
        states = build_states(Z)
        fam = {}
        for name in ("Power", "A1", "Q1", "P1", "P2"):
            cand = candidate_indices(states, name)
            fam[name] = {
                "count": len(cand),
                "fraction": float(len(cand) / len(states)),
                "cand": cand,
                "jumps": jump_sizes(states, cand),
            }
        rec = records(states)
        out[Z] = {"states": states, "families": fam, "records": rec}
    return out


def signature(data):
    """Comparable signature for the 60/80-digit check."""
    sig = {}
    for Z, d in data.items():
        sig[Z] = {
            "n": len(d["states"]),
            "counts": {k: v["count"] for k, v in d["families"].items()},
            "cand": {k: list(v["cand"]) for k, v in d["families"].items()},
            "records": len(d["records"]),
        }
    return sig


def make_plot(data):
    # matplotlib style: black-and-white with Computer Modern-like serif fonts
    plt.rcParams.update({
        "font.family": "serif",
        "mathtext.fontset": "cm",
        "font.size": 8,
        "axes.linewidth": 0.6,
        "xtick.major.width": 0.5,
        "ytick.major.width": 0.5,
        "xtick.minor.width": 0.4,
        "ytick.minor.width": 0.4,
        "pdf.fonttype": 42,
        "ps.fonttype": 42,
    })

    fig, axes = plt.subplots(2, 2, figsize=(7.0, 5.1))
    ax = axes[0, 0]
    styles = {
        "Power": dict(ls="-", marker="o", color="black", lw=1.0, ms=3.2),
        "A1":    dict(ls="--", marker="s", color="0.25", lw=0.9, ms=3.2),
        "Q1":    dict(ls=":", marker="^", color="black", lw=1.0, ms=3.4),
        "P1":    dict(ls="-.", marker="v", color="0.45", lw=0.9, ms=3.4),
    }
    labels = {
        "Power": r"Power $\alpha=1/2$",
        "A1":    r"$A_1(1,1/2)$",
        "Q1":    r"$Q_1(1,2)$",
        "P1":    r"$P_1$ (restricted)",
        "P2":    r"$P_2$ (restricted)",
    }
    ns = [len(data[Z]["states"]) for Z in CUTOFFS]
    for name in ("Power", "A1", "Q1", "P1"):
        ys = [data[Z]["families"][name]["fraction"] for Z in CUTOFFS]
        ax.plot(ns, ys, label=labels[name], **styles[name])
    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xlabel(r"CA states $N$ in prefix")
    ax.set_ylabel("candidate fraction")
    ax.set_title("(a) Prefix candidate fractions", fontsize=8.5)
    ax.set_xticks(ns)
    ax.set_xticklabels([f"{n:,}" for n in ns], fontsize=7.2)
    ax.xaxis.set_minor_formatter(plt.NullFormatter())
    ax.xaxis.set_minor_locator(plt.NullLocator())
    ax.legend(fontsize=6.4, loc="lower left", frameon=True, framealpha=1.0, edgecolor="0.7")
    ax.grid(True, which="major", ls=":", lw=0.35, color="0.78")

    # top right: jump tail at largest cutoff
    ax = axes[0, 1]
    Z = CUTOFFS[-1]
    for name in ("Power", "A1", "Q1", "P1"):
        js = sorted(data[Z]["families"][name]["jumps"])
        if not js:
            continue
        xs = sorted(set(js))
        ys = [(sum(1 for w in js if w >= m)) / len(js) for m in xs]
        ax.step(xs, ys, where="post", label=labels[name],
                color=styles[name]["color"], ls=styles[name]["ls"], lw=0.95)
        # markers at a few points for black/white readability
        if len(xs) > 0:
            mark_idx = sorted(set([0, len(xs)//3, 2*len(xs)//3, len(xs)-1]))
            ax.plot([xs[i] for i in mark_idx], [ys[i] for i in mark_idx],
                    linestyle="none", marker=styles[name]["marker"],
                    color=styles[name]["color"], ms=2.6, mfc="white", mew=0.7)
    ax.set_xscale("log")
    ax.set_yscale("log")
    ax.set_xlabel("distinct prime factors in candidate quotient")
    ax.set_ylabel(r"tail fraction $\mathbb{P}(W\geq m)$")
    ax.set_title(r"(b) Jump tails at $z=10^5$", fontsize=8.5)
    ax.legend(fontsize=6.4, loc="lower left", frameon=True, framealpha=1.0, edgecolor="0.7")
    ax.grid(True, which="major", ls=":", lw=0.35, color="0.78")

    # bottom left: detrended ordinate vs u
    ax = axes[1, 0]
    states = data[CUTOFFS[-1]]["states"]
    us = [float(s["u"]) for s in states]
    ys = [float(s["rho"] - mp.exp(mp.euler) * s["u"]) for s in states]
    ax.scatter(us, ys, s=1.2, color="0.65", linewidths=0, label="CA prefix states")
    pc = data[CUTOFFS[-1]]["families"]["P1"]["cand"]
    ax.plot([us[i] for i in pc], [ys[i] for i in pc], linestyle="none",
            marker="o", ms=3.0, mfc="white", mec="black", mew=0.8,
            label=r"intercept-eligible $P_1$")
    ax.set_xlabel(r"$u=\log t=\log\log n$")
    ax.set_ylabel(r"$\rho(n)-e^\gamma u$")
    ax.set_title(r"(c) Detrended CA prefix at $z=10^5$", fontsize=8.5)
    ax.legend(fontsize=6.4, loc="lower right", frameon=True, framealpha=1.0, edgecolor="0.7")
    ax.grid(True, which="major", ls=":", lw=0.35, color="0.78")

    # bottom right: Robin quotient deficit against index
    ax = axes[1, 1]
    rec = data[CUTOFFS[-1]]["records"]
    # strict records including reference
    ax.plot([i + 1 for i in rec],
            [float(mp.exp(mp.euler) - states[i]["rho"] / states[i]["u"]) for i in rec],
            color="0.25", lw=0.9, marker=".", ms=1.4, label="strict CA-tail records")
    pc = data[CUTOFFS[-1]]["families"]["P1"]["cand"]
    ax.plot([i + 1 for i in pc],
            [float(mp.exp(mp.euler) - states[i]["rho"] / states[i]["u"]) for i in pc],
            linestyle="none", marker="o", ms=3.0, mfc="white", mec="black", mew=0.8,
            label=r"$P_1$ prefix candidates")
    ax.set_yscale("log")
    ax.set_xlabel("CA index")
    ax.set_ylabel(r"$e^\gamma-G(n)$")
    ax.set_title(r"(d) Robin quotient deficit", fontsize=8.5)
    ax.legend(fontsize=6.4, loc="upper right", frameon=True, framealpha=1.0, edgecolor="0.7")
    ax.grid(True, which="major", ls=":", lw=0.35, color="0.78")

    fig.tight_layout(pad=0.45)
    out = ROOT / "figure2.pdf"
    fig.savefig(out, bbox_inches="tight")
    fig.savefig(ROOT / "figure2_preview.png", dpi=160, bbox_inches="tight")
    plt.close(fig)


def main():
    data80 = compute(80)
    data60 = compute(60)
    assert signature(data80) == signature(data60), "60-digit and 80-digit runs disagree"
    mp.mp.dps = 80
    # print/write summary used in Table 1
    summary = {}
    for Z in CUTOFFS:
        d = data80[Z]
        summary[str(Z)] = {
            "ca_states": len(d["states"]),
            "counts": {k: v["count"] for k, v in d["families"].items()},
            "max_jump": {k: (max(v["jumps"]) if v["jumps"] else 0) for k, v in d["families"].items()},
            "records_including_reference": len(d["records"]),
        }
    (ROOT / "numerics_summary.json").write_text(json.dumps(summary, indent=2) + "\n")
    print(json.dumps(summary, indent=2))
    make_plot(data80)


if __name__ == "__main__":
    main()
