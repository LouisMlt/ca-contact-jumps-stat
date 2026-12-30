#!/usr/bin/env python3
import importlib.util, bisect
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
states = data[30000]["states"]
X = [mp.exp(mp.sqrt(s["u"])) for s in states]
Y = [s["rho"] for s in states]
hull = mf.upper_hull(X, Y)

def hull_value(i):
    pos = bisect.bisect_right(hull, i) - 1
    pos = max(0, min(pos, len(hull) - 2))
    a, b = hull[pos], hull[pos+1]
    return Y[a] if a == b else Y[a] + (Y[b] - Y[a]) * (X[i] - X[a]) / (X[b] - X[a])

lo, hi = 1750, 1850  # manuscript vertices 1751..1851
x0, x1, y0, y1 = X[lo], X[hi], Y[lo], Y[hi]
slope = (y1 - y0) / (x1 - x0)
def resid(v):
    return float((v - (y0 + slope * (X[0] if False else 0) )) )  # unused

indices = list(range(lo + 1, hi + 2))
xcoord = {i: float(X[i-1] - X[lo]) for i in indices}
res = {i: float((Y[i-1] - (y0 + slope * (X[i-1] - x0))) * 1000) for i in indices}
hres = {i: float((hull_value(i-1) - (y0 + slope * (X[i-1] - x0))) * 1000) for i in indices}
contacts = sorted(i for i in (h + 1 for h in hull) if lo + 1 <= i <= hi + 1)
local_max = [i for i in indices[1:-1] if res[i] > res[i-1] and res[i] > res[i+1]]
noncontact_max = [i for i in local_max if i not in contacts]
contact_max = [i for i in local_max if i in contacts]

plt.rcParams.update({"font.family": "serif", "mathtext.fontset": "cm", "font.size": 8,
                     "axes.linewidth": 0.6, "pdf.fonttype": 42, "ps.fonttype": 42})
fig, ax = plt.subplots(figsize=(7.4, 3.6))
ax.plot([xcoord[i] for i in indices], [res[i] for i in indices], "-o", color="0.6", lw=0.55, ms=2.2,
        mfc="white", mec="0.55", mew=0.6, label="CA states (raw height)")
ax.plot([xcoord[i] for i in indices], [hres[i] for i in indices], color="black", lw=1.25, label="upper concave hull")
ax.plot([xcoord[i] for i in contacts], [res[i] for i in contacts], "o", ms=3.6, mfc="black", mec="black", label="contacts (hull vertices)")
ax.plot([xcoord[i] for i in local_max], [res[i] for i in local_max], "D", ms=5.0, mfc="white", mec="black", mew=0.9,
        label="raw local maxima")
for i in noncontact_max:
    ax.annotate(rf"$a_{{{i}}}$" + "\n(noncontact)", (xcoord[i], res[i]), xytext=(0, 9), textcoords="offset points",
                ha="center", va="bottom", fontsize=6.1)
for i in contact_max:
    ax.annotate(rf"$a_{{{i}}}$", (xcoord[i], res[i]), xytext=(0, -12), textcoords="offset points",
                ha="center", va="top", fontsize=6.1)
ax.set_xlabel(r"$X_i-X_{1751}$,  $X_i=\exp(\sqrt{\log t_i})$", fontsize=7.2)
ax.set_ylabel("height above window chord ($10^{-3}$)")
ax.set_title(r"$A_1(1,1/2)$, $z\leq3\cdot10^4$: height above chord $a_{1751}a_{1851}$", fontsize=8.6)
ax.set_xlim(min(xcoord.values()) - 0.03, max(xcoord.values()) + 0.06)
ax.set_ylim(-0.004, max(res.values()) * 1.18)
ax.legend(fontsize=6.1, loc="upper left", frameon=True, edgecolor="0.75")
ax.grid(True, ls=":", lw=0.35, color="0.82")
ax.text(0.99, 0.03,
        "A hull vertex need not be a local maximum of the raw height,\n"
        "and a noncontact can be a raw local maximum below the hull.",
        transform=ax.transAxes, ha="right", va="bottom", fontsize=6.3,
        bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="0.75", lw=0.5))
fig.tight_layout(pad=0.4)
out = Path(__file__).resolve().parent / "local_maxima_demo.pdf"
fig.savefig(out, bbox_inches="tight")
fig.savefig(Path(__file__).resolve().parent / "local_maxima_demo_preview.png", dpi=170, bbox_inches="tight")
print("noncontact local maxima", noncontact_max)
print("contact local maxima", contact_max)
print("all contacts in window", contacts)
