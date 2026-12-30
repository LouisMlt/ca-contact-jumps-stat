#!/usr/bin/env python3
"""Figure 4 proposal: quantitative validation of the clean-pair expansion."""
import importlib.util, math, statistics
from pathlib import Path
import mpmath as mp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("mf", ROOT / "scripts" / "make_figure2.py")
mf = importlib.util.module_from_spec(spec); spec.loader.exec_module(mf)
mp.mp.dps = 60
data = mf.compute(60)
states = data[100000]["states"]
X = [mp.exp(mp.sqrt(s["u"])) for s in states]
Y = [s["rho"] for s in states]
hull = mf.upper_hull(X, Y)

def Kfun(u):
    return 1 - mp.mpf("0.5") / mp.sqrt(u) + mp.mpf("0.5") / u

rows = []
for pos in range(1, len(hull) - 1):
    c = hull[pos]; prev = hull[pos - 1]; nxt = hull[pos + 1]
    m = c - prev; n = nxt - c
    block = range(prev + 1, nxt + 1)
    # eligibility: all transitions of both adjacent faces are simple first-prime events
    if not all(states[k]["b"] == 1 for k in block):
        continue
    q = [states[k]["prime"] for k in block]
    g = [(q[j + 1] - q[j]) / mp.log(q[j]) for j in range(len(q) - 1)]
    g0 = g[m - 1]
    K = Kfun(states[c]["u"])
    pred = g0 - K
    for h in range(1, m):
        pred -= mp.mpf(m - h) / m * (K - g[m - 1 - h])
    for h in range(1, n):
        pred -= mp.mpf(n - h) / n * (K - g[m - 1 + h])
    muL = (Y[c] - Y[prev]) / (X[c] - X[prev])
    muR = (Y[nxt] - Y[c]) / (X[nxt] - X[c])
    H = mp.mpf(c + 1) * (mp.log(muL) - mp.log(muR))
    err = abs(pred - H)
    if m == 1 and n == 1:
        grp = 0
    elif m == 1 or n == 1:
        grp = 1
    else:
        grp = 2
    rows.append(dict(i=c + 1, p=int(q[m - 1]), pred=float(pred), H=float(H), err=float(err),
                     m=m, n=n, grp=grp))

errs = [r["err"] for r in rows]
stats = dict(n=len(rows), pmin=min(r["p"] for r in rows), pmax=max(r["p"] for r in rows),
             med=statistics.median(errs), rmse=math.sqrt(sum(e * e for e in errs) / len(errs)),
             max=max(errs))
print("stats", stats)
for grp, name in [(0, "m=n=1"), (1, "one singleton"), (2, "both >=2")]:
    sub = [r for r in rows if r["grp"] == grp]
    e = [r["err"] for r in sub]
    print(name, len(sub), statistics.median(e), math.sqrt(sum(x*x for x in e)/len(e)), max(e))
highlight = next(r for r in rows if r["i"] == 9152)
print("highlight", highlight)

plt.rcParams.update({"font.family": "serif", "mathtext.fontset": "cm", "font.size": 8,
                     "axes.linewidth": 0.6, "xtick.major.width": 0.5, "ytick.major.width": 0.5,
                     "pdf.fonttype": 42, "ps.fonttype": 42})

styles = [
    dict(color="black", marker="o", ms=3.0, mfc="black", mec="black", lw=0.0, label=r"both faces $L=1$"),
    dict(color="0.45", marker="s", ms=3.0, mfc="white", mec="0.45", lw=0.0, label=r"exactly one face $L=1$"),
    dict(color="0.1", marker="^", ms=3.1, mfc="white", mec="0.1", lw=0.0, label=r"both faces $L\geq2$"),
]

fig, axes = plt.subplots(1, 2, figsize=(10.4, 3.9))

# Panel (a): predicted vs measured
ax = axes[0]
for grp in range(3):
    sub = [r for r in rows if r["grp"] == grp]
    st = styles[grp]
    ax.scatter([r["pred"] for r in sub], [r["H"] for r in sub], s=9, marker=st["marker"],
               facecolors=st["mfc"], edgecolors=st["mec"], linewidths=0.5, label=st["label"], alpha=0.85)
lo, hi = 1e-3, 7.0
ax.plot([lo, hi], [lo, hi], "--", color="black", lw=0.8, label=r"identity $y=x$")
ax.scatter([highlight["pred"]], [highlight["H"]], marker="*", s=95, facecolors="white",
           edgecolors="black", linewidths=0.9, zorder=5, label=r"$a_{9152}$ example")
ax.set_xscale("log"); ax.set_yscale("log")
ax.set_xlim(lo, hi); ax.set_ylim(lo, hi)
ax.set_aspect("equal", adjustable="box")
ax.set_xlabel(r"predicted $H_i^{\mathrm{pred}}$ from Theorem 1 expansion")
ax.set_ylabel(r"measured $H_i$ from hull slopes")
ax.set_title("(a) Predicted versus measured supporting margins", fontsize=8.5)
ax.grid(True, which="major", ls=":", lw=0.35, color="0.82")
ax.legend(fontsize=5.8, loc="upper left", frameon=True, edgecolor="0.75")

# Panel (b): absolute error vs prime size
ax = axes[1]
for grp in range(3):
    sub = [r for r in rows if r["grp"] == grp]
    st = styles[grp]
    ax.scatter([r["p"] for r in sub], [r["err"] for r in sub], s=9, marker=st["marker"],
               facecolors=st["mfc"], edgecolors=st["mec"], linewidths=0.5, alpha=0.85)
ax.scatter([highlight["p"]], [highlight["err"]], marker="*", s=95, facecolors="white",
           edgecolors="black", linewidths=0.9, zorder=5)
ax.annotate(r"$a_{9152}$ (p=93407), error $2.2\times10^{-5}$", xy=(highlight["p"], highlight["err"]),
            xytext=(-98, 6), textcoords="offset points", fontsize=5.9,
            arrowprops=dict(arrowstyle="->", lw=0.5))
# binned medians
bins = [10**2, 3*10**2, 10**3, 3*10**3, 10**4, 3*10**4, 10**5]
bx, by = [], []
for a, b in zip(bins[:-1], bins[1:]):
    sub = [r["err"] for r in rows if a <= r["p"] < b]
    if sub:
        bx.append(math.sqrt(a * b)); by.append(statistics.median(sub))
ax.plot(bx, by, "-", color="black", lw=1.0, marker="o", ms=3.0, mfc="white", mec="black", label="binned median")
ax.set_xscale("log"); ax.set_yscale("log")
ax.set_xlim(200, 1.4e5)
ax.set_ylim(8e-6, 3.0)
ax.set_xlabel(r"contact prime $p$")
ax.set_ylabel(r"absolute error $|H_i^{\mathrm{pred}}-H_i|$")
ax.set_title("(b) Absolute error versus prime size", fontsize=8.5)
ax.grid(True, which="major", ls=":", lw=0.35, color="0.82")
ax.legend(fontsize=5.8, loc="upper right", frameon=True, edgecolor="0.75")
ax.text(0.02, 0.03,
        f"$A_1(1,1/2)$, $z\\leq10^5$: {stats['n']} clean-block contacts\n"
        f"prime range {stats['pmin']}–{stats['pmax']}\n"
        f"median $|$err$|$ = {stats['med']:.4f}, RMSE = {stats['rmse']:.4f}\n"
        f"max $|$err$|$ = {stats['max']:.4f}",
        transform=ax.transAxes, ha="left", va="bottom", fontsize=5.8,
        bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="0.7", lw=0.5))

fig.tight_layout(pad=0.45)
out = Path(__file__).resolve().parent / "figure4_validation.pdf"
fig.savefig(out, bbox_inches="tight")
fig.savefig(Path(__file__).resolve().parent / "figure4_validation_preview.png", dpi=170, bbox_inches="tight")
print("saved", out)
