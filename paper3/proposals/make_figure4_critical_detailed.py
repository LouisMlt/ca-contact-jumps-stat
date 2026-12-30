#!/usr/bin/env python3
"""Figure 4 proposal: critical curvature, mean margin collapse and contact sparsity.

Computes the A_1(1,1/2) prefix upper hull strictly from the classical CA
prime-power events through z <= 3*10^7.  For every recorded prefix the
terminal hull vertex is removed before forming D_N and the mean margin; the
latter keeps zero margins at all non-contact states.  No convergence rate or
monotonicity is imposed.
"""
import importlib.util
import json
import math
import time
from pathlib import Path

import mpmath as mp
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.gridspec import GridSpecFromSubplotSpec

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
spec = importlib.util.spec_from_file_location("mf", ROOT / "scripts" / "make_figure2.py")
mf = importlib.util.module_from_spec(spec)
spec.loader.exec_module(mf)

Z_MAX = 30_000_000
DPS = 55
ZMARKS = [100, 1_000, 10_000, 30_000, 100_000, 300_000,
          1_000_000, 3_000_000, 10_000_000, 30_000_000]


def compute_series(Z=Z_MAX, dps=DPS):
    mp.mp.dps = dps
    t0 = time.time()
    states = mf.build_states(Z)
    print(f"built {len(states):,} states through z <= {Z:,} "
          f"({time.time() - t0:.1f}s)", flush=True)
    X = [mp.exp(mp.sqrt(s["u"])) for s in states]
    Y = [s["rho"] for s in states]

    def log_slope(a, b):
        return math.log(float(Y[b] - Y[a])) - math.log(float(X[b] - X[a]))

    def contribution(a, b, c):
        # manuscript index i = state index + 1
        H = (b + 1) * (log_slope(a, b) - log_slope(b, c))
        return H if H > 0.0 else 0.0

    Nmax = len(states)
    checkpoint = set(range(2, min(Nmax, 20_000) + 1))
    if Nmax > 20_000:
        for j in range(4_000):
            n = round(20_000 * (Nmax / 20_000) ** (j / 3_999))
            checkpoint.add(min(Nmax, max(2, n)))
    mark_i = 0
    next_mark = ZMARKS[0]

    hull = [0]
    contribs = [0.0]
    sumH = 0.0
    compensation = 0.0  # Kahan compensation for pushes and pops

    def add_H(v):
        nonlocal sumH, compensation
        y = v - compensation
        t = sumH + y
        compensation = (t - sumH) - y
        sumH = t

    cols = {k: [] for k in ("N", "z", "u", "K", "C", "D", "Craw", "Draw", "Hbar")}

    def record(k):
        N = k + 1
        z = float(states[k]["z"])
        u = float(states[k]["u"])
        K = 1.0 - 0.5 / math.sqrt(u) + 0.5 / u
        C = len(hull) - 2       # nonreference interior prefix contacts
        Craw = len(hull) - 1    # includes forced terminal vertex
        cols["N"].append(N)
        cols["z"].append(z)
        cols["u"].append(u)
        cols["K"].append(K)
        cols["C"].append(C)
        cols["D"].append(C / N)
        cols["Craw"].append(Craw)
        cols["Draw"].append(Craw / N)
        cols["Hbar"].append(sumH / N)

    for k in range(1, Nmax):
        while len(hull) >= 2:
            i, j = hull[-2], hull[-1]
            if (Y[j] - Y[i]) * (X[k] - X[j]) <= (Y[k] - Y[j]) * (X[j] - X[i]):
                add_H(-contribs[-2])
                hull.pop()
                contribs.pop()
            else:
                break
        if len(hull) >= 2:
            v = contribution(hull[-2], hull[-1], k)
            contribs[-1] = v
            add_H(v)
        hull.append(k)
        contribs.append(0.0)

        N = k + 1
        zk = float(states[k]["z"])
        take = N in checkpoint
        while mark_i < len(ZMARKS) and zk >= ZMARKS[mark_i]:
            take = True
            mark_i += 1
        if take:
            record(k)

    return {k: np.array(v) for k, v in cols.items()}


def make_plot(data):
    N, z, u, K = data["N"], data["z"], data["u"], data["K"]
    dens, Draw, Hbar = data["D"], data["Draw"], data["Hbar"]
    logz = np.log(z)
    lead = 0.5 / np.sqrt(logz)
    lam = lead - 0.5 / logz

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

    fig = plt.figure(figsize=(7.25, 7.15))
    outer = fig.add_gridspec(2, 2, height_ratios=[1.52, 1.0], hspace=0.34, wspace=0.27,
                             left=0.095, right=0.982, top=0.965, bottom=0.075)
    ax_a = fig.add_subplot(outer[0, 0])
    right_gs = GridSpecFromSubplotSpec(2, 1, subplot_spec=outer[0, 1],
                                       height_ratios=[1.65, 1.0], hspace=0.10)
    ax_b = fig.add_subplot(right_gs[0, 0])
    ax_rat = fig.add_subplot(right_gs[1, 0], sharex=ax_b)
    ax_c = fig.add_subplot(outer[1, :])

    xmin, xmax = 25.0, 4.0e7
    xticks = [1e2, 1e4, 1e6, 3e7]
    xticklabels = [r"$10^2$", r"$10^4$", r"$10^6$", r"$3\!\cdot\!10^7$"]

    # (a) exact normalized curvature at the CA states
    ax_a.plot(z, K, color="0.15", lw=1.0)
    ax_a.axhline(1.0, color="black", lw=0.7, ls="--")
    ax_a.set_xscale("log")
    ax_a.set_xlim(xmin, xmax)
    ax_a.set_ylim(0.870, 1.006)
    ax_a.set_xticks(xticks)
    ax_a.set_xticklabels(xticklabels)
    ax_a.set_xlabel(r"event coordinate $z_N$", fontsize=7.4)
    ax_a.set_ylabel(r"normalized curvature $K_f(t_N)$", fontsize=7.4)
    ax_a.set_title(r"(a) Critical curvature approaching 1", fontsize=8.4)
    ax_a.text(0.035, 0.87,
              r"$K_f(t)=1-\frac{1}{2\sqrt{\log t}}+\frac{1}{2\log t}$",
              transform=ax_a.transAxes, ha="left", va="top", fontsize=6.1,
              bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="0.75", lw=0.45))
    ax_a.text(0.97, 0.905, "limit $1$", transform=ax_a.transAxes,
              ha="right", va="bottom", fontsize=6.3)
    ax_a.text(0.97, 0.055,
              rf"$N={int(N[-1]):,}$ CA states" "\n"
              rf"$K_f(t_N)={K[-1]:.4f}$ at $z_N\approx3\cdot10^7$",
              transform=ax_a.transAxes, ha="right", va="bottom", fontsize=5.5,
              bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="0.75", lw=0.45))
    ax_a.grid(True, which="major", ls=":", lw=0.35, color="0.82")

    # (b) cumulative mean margin, with zero contribution from noncontacts
    mask_plot = z >= 300
    ax_b.plot(z[mask_plot], lead[mask_plot], color="0.45", lw=0.85, ls="--",
              label=r"leading $1/(2\sqrt{\log z_N})$")
    ax_b.plot(z[mask_plot], lam[mask_plot], color="0.15", lw=0.85, ls="-.",
              label=r"$\Lambda_A(\log z_N)$")
    ax_b.plot(z[mask_plot], Hbar[mask_plot], color="black", lw=1.05,
              label=r"prefix mean $\overline{H}_N$")
    ax_b.set_xscale("log")
    ax_b.set_xlim(xmin, xmax)
    ax_b.set_ylim(0.070, 0.248)
    ax_b.set_xticks(xticks)
    ax_b.tick_params(labelbottom=False)
    ax_b.set_ylabel(r"mean margin $\frac{1}{N}\sum_{i\leq N}H_i$", fontsize=7.4)
    ax_b.set_title(r"(b) Mean margin including zero noncontacts", fontsize=8.4)
    ax_b.grid(True, which="major", ls=":", lw=0.35, color="0.82")
    ax_b.legend(fontsize=5.2, loc="upper right", frameon=True, framealpha=1.0,
                edgecolor="0.75", handlelength=2.0, borderpad=0.35)

    # ratio subpanel, aligned with (b)
    rmask = z >= 1_000
    ax_rat.plot(z[rmask], Hbar[rmask] / lead[rmask], color="0.45", lw=0.80, ls="--",
                label=r"$\overline{H}_N\,/\,[2\sqrt{\log z_N}]^{-1}$")
    ax_rat.plot(z[rmask], Hbar[rmask] / lam[rmask], color="black", lw=0.90, ls="-.",
                label=r"$\overline{H}_N/\Lambda_A$")
    ax_rat.axhline(1.0, color="0.25", lw=0.55, ls=":")
    ax_rat.set_xscale("log")
    ax_rat.set_xlim(xmin, xmax)
    ax_rat.set_ylim(0.68, 1.48)
    ax_rat.set_xticks(xticks)
    ax_rat.set_xticklabels(xticklabels)
    ax_rat.set_yticks([0.8, 1.0, 1.2, 1.4])
    ax_rat.tick_params(axis="y", labelsize=6.2, length=2.5, pad=2)
    ax_rat.tick_params(axis="x", labelsize=6.8)
    ax_rat.set_xlabel(r"event coordinate $z_N$", fontsize=7.2)
    ax_rat.set_ylabel("ratio", fontsize=6.8)
    ax_rat.grid(True, which="major", ls=":", lw=0.30, color="0.85")
    ax_rat.legend(fontsize=4.8, loc="upper right", frameon=False, handlelength=1.8,
                  borderpad=0.2, labelspacing=0.25)
    ax_rat.text(0.02, 0.92, r"$z_N\geq10^3$", transform=ax_rat.transAxes,
                ha="left", va="top", fontsize=5.0, color="0.3")

    # (c) finite-prefix contact density, terminal vertex excluded/retained
    cmask = z >= 100
    ax_c.plot(z[cmask], Draw[cmask], color="0.62", lw=0.55, ls=":",
              label="including terminal vertex")
    ax_c.plot(z[cmask], dens[cmask], color="black", lw=0.85,
              label="terminal vertex excluded")
    ax_c.set_xscale("log")
    ax_c.set_xlim(80.0, xmax)
    ax_c.set_ylim(0.095, 0.292)
    ax_c.set_xticks([1e2, 1e3, 1e4, 1e5, 1e6, 1e7, 3e7])
    ax_c.set_xticklabels([r"$10^2$", r"$10^3$", r"$10^4$", r"$10^5$",
                          r"$10^6$", r"$10^7$", r"$3\!\cdot\!10^7$"])
    ax_c.set_xlabel(r"event coordinate $z_N$", fontsize=7.4)
    ax_c.set_ylabel(r"prefix contact density $D_N$", fontsize=7.4)
    ax_c.set_title(r"(c) Finite-prefix contact density on the CA tail", fontsize=8.4)
    ax_c.grid(True, which="major", ls=":", lw=0.35, color="0.82")
    ax_c.legend(fontsize=5.8, loc="upper right", frameon=True, framealpha=1.0,
                edgecolor="0.75", handlelength=2.1)
    ax_c.text(0.012, 0.955,
              r"actual finite-prefix upper hull; not certified global contacts",
              transform=ax_c.transAxes, ha="left", va="top", fontsize=5.6,
              bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="0.75", lw=0.45))
    ax_c.text(0.985, 0.58,
              rf"$z_N=3\cdot10^7$: $D_N={dens[-1]:.4f}$",
              transform=ax_c.transAxes, ha="right", va="center", fontsize=5.8,
              bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="0.75", lw=0.45))

    out = HERE / "figure4_critical_detailed.pdf"
    fig.savefig(out, bbox_inches="tight")
    fig.savefig(HERE / "figure4_critical_detailed_preview.png", dpi=180, bbox_inches="tight")
    plt.close(fig)
    print("saved", out)


def write_summary(data):
    N, z, K, dens, Draw, Hbar = (data[k] for k in ("N", "z", "K", "D", "Draw", "Hbar"))
    rows = []
    for zmark in ZMARKS:
        i = int(np.argmin(np.abs(z - zmark)))
        u_theory = math.log(z[i])
        lead = 0.5 / math.sqrt(u_theory)
        lam = lead - 0.5 / u_theory
        rows.append({
            "z": float(z[i]),
            "N": int(N[i]),
            "K_f": float(K[i]),
            "D_N": float(dens[i]),
            "D_N_with_terminal": float(Draw[i]),
            "mean_H": float(Hbar[i]),
            "leading": float(lead),
            "Lambda_A": float(lam),
            "ratio_leading": float(Hbar[i] / lead),
            "ratio_Lambda_A": float(Hbar[i] / lam),
        })
    summary = {
        "family": "A_1(1,1/2)",
        "Z_max": Z_MAX,
        "dps": DPS,
        "states_total": int(N[-1]),
        "prefix_contacts_terminal_excluded": int(data["C"][-1]),
        "prefix_contacts_with_terminal": int(data["Craw"][-1]),
        "cutoffs": rows,
    }
    out = HERE / "figure4_critical_summary.json"
    out.write_text(json.dumps(summary, indent=2) + "\n")
    print("saved", out)


def main():
    data = compute_series()
    np.savez_compressed(HERE / "figure4_critical_data.npz", **data)
    make_plot(data)
    write_summary(data)


if __name__ == "__main__":
    main()
