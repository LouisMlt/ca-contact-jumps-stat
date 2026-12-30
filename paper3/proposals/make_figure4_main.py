#!/usr/bin/env python3
"""Simplified main-text Figure 4: curvature, margin collapse, contact sparsity."""
from pathlib import Path
import math
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
DATA = HERE / "figure4_critical_data.npz"
if not DATA.exists():
    raise SystemExit("run make_figure4_critical_detailed.py first to generate figure4_critical_data.npz")
D = np.load(DATA)
z, K, dens, Hbar = D["z"], D["K"], D["D"], D["Hbar"]
logz = np.log(z)
lead = 0.5 / np.sqrt(logz)

plt.rcParams.update({
    "font.family": "serif", "mathtext.fontset": "cm", "font.size": 7.5,
    "axes.linewidth": 0.6, "xtick.major.width": 0.5, "ytick.major.width": 0.5,
    "pdf.fonttype": 42, "ps.fonttype": 42,
})
fig, axes = plt.subplots(1, 3, figsize=(7.2, 2.75))
fig.subplots_adjust(left=0.075, right=0.985, top=0.86, bottom=0.22, wspace=0.34)
xmin, xmax = 25.0, 4.0e7
xticks = [1e2, 1e4, 1e6, 3e7]
labels = [r"$10^2$", r"$10^4$", r"$10^6$", r"$3\!\cdot\!10^7$"]

ax = axes[0]
ax.plot(z, K, color="0.15", lw=1.0)
ax.axhline(1.0, color="black", lw=0.65, ls="--")
ax.set_xscale("log"); ax.set_xlim(xmin, xmax); ax.set_ylim(0.870, 1.006)
ax.set_xticks(xticks); ax.set_xticklabels(labels, fontsize=6.4)
ax.set_xlabel(r"$z_N$", fontsize=7.0)
ax.set_ylabel(r"$K_f(t_N)$", fontsize=7.0)
ax.set_title(r"(a) critical curvature", fontsize=8.0)
ax.text(0.04, 0.90, "limit $1$", transform=ax.transAxes, ha="left", va="top", fontsize=5.8)
ax.text(0.96, 0.06, rf"$K_f={K[-1]:.4f}$", transform=ax.transAxes, ha="right", va="bottom", fontsize=5.8,
        bbox=dict(boxstyle="round,pad=0.2", fc="white", ec="0.75", lw=0.4))
ax.grid(True, which="major", ls=":", lw=0.3, color="0.82")

ax = axes[1]
m = z >= 300
ax.plot(z[m], lead[m], color="0.45", lw=0.85, ls="--", label=r"$1/(2\sqrt{\log z_N})$")
ax.plot(z[m], Hbar[m], color="black", lw=1.0, label=r"$\overline{H}_N$")
ax.set_xscale("log"); ax.set_xlim(xmin, xmax); ax.set_ylim(0.070, 0.235)
ax.set_xticks(xticks); ax.set_xticklabels(labels, fontsize=6.4)
ax.set_xlabel(r"$z_N$", fontsize=7.0)
ax.set_ylabel(r"mean margin", fontsize=7.0)
ax.set_title(r"(b) mean-margin collapse", fontsize=8.0)
ax.legend(fontsize=5.2, loc="upper right", frameon=False, handlelength=1.8)
ax.text(0.96, 0.06, rf"$\overline{{H}}_N={Hbar[-1]:.4f}$", transform=ax.transAxes,
        ha="right", va="bottom", fontsize=5.8,
        bbox=dict(boxstyle="round,pad=0.2", fc="white", ec="0.75", lw=0.4))
ax.grid(True, which="major", ls=":", lw=0.3, color="0.82")

ax = axes[2]
m = z >= 100
ax.plot(z[m], dens[m], color="black", lw=0.9)
ax.set_xscale("log"); ax.set_xlim(80.0, xmax); ax.set_ylim(0.095, 0.292)
ax.set_xticks([1e2, 1e4, 1e6, 3e7]); ax.set_xticklabels(labels, fontsize=6.4)
ax.set_xlabel(r"$z_N$", fontsize=7.0)
ax.set_ylabel(r"$D_N$", fontsize=7.0)
ax.set_title(r"(c) contact sparsity", fontsize=8.0)
ax.text(0.96, 0.90, rf"$D_N={dens[-1]:.4f}$", transform=ax.transAxes, ha="right", va="top", fontsize=5.8,
        bbox=dict(boxstyle="round,pad=0.2", fc="white", ec="0.75", lw=0.4))
ax.grid(True, which="major", ls=":", lw=0.3, color="0.82")

out = ROOT / "figures" / "figure4_critical_main.pdf"
fig.savefig(out, bbox_inches="tight")
fig.savefig(HERE / "figure4_critical_main_preview.png", dpi=180, bbox_inches="tight")
print("saved", out)
