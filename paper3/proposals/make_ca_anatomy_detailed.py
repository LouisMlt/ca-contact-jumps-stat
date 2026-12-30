#!/usr/bin/env python3
"""Data-driven data + geometry illustration of Paper III contact analysis."""
import importlib.util
from pathlib import Path

import mpmath as mp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location("mf", ROOT / "scripts" / "make_figure2.py")
mf = importlib.util.module_from_spec(spec); spec.loader.exec_module(mf)
mp.mp.dps = 60
data = mf.compute(60)

plt.rcParams.update({
    "font.family": "serif",
    "mathtext.fontset": "cm",
    "font.size": 8,
    "axes.linewidth": 0.6,
    "xtick.major.width": 0.5,
    "ytick.major.width": 0.5,
    "pdf.fonttype": 42,
    "ps.fonttype": 42,
})

fig, axes = plt.subplots(1, 3, figsize=(12.6, 4.8), gridspec_kw={"width_ratios": [1.18, 1.0, 1.68]})

# ===========================================================================
# Panel (a): actual hull on A1(1,1/2), z <= 30000, CA vertices 18..53
# ===========================================================================
states = data[30000]["states"]
X = [mp.exp(mp.sqrt(s["u"])) for s in states]
Y = [s["rho"] for s in states]
hull = mf.upper_hull(X, Y)
lo, hi = 17, 52
contacts = [i for i in hull if lo <= i <= hi]
x0, x1, y0, y1 = X[lo], X[hi], Y[lo], Y[hi]
base_slope = (y1 - y0) / (x1 - x0)

ax = axes[0]
idx = list(range(lo, hi + 1))
xs_a = [float(X[i] - X[lo]) for i in idx]
res = [float((Y[i] - (y0 + base_slope * (X[i] - x0))) * 1000) for i in idx]
cxs = [float(X[i] - X[lo]) for i in contacts]
cres = [float((Y[i] - (y0 + base_slope * (X[i] - x0))) * 1000) for i in contacts]
ax.plot(xs_a, res, "o", ms=2.5, mfc="white", mec="0.55", mew=0.6, label="CA states")
ax.plot(cxs, cres, color="black", lw=1.0, marker="o", ms=3.4, mfc="black", label="upper hull / contacts")
for k, (a, b) in enumerate(zip(contacts, contacts[1:])):
    mx = 0.5 * (cxs[k] + cxs[k+1])
    my = 0.5 * (cres[k] + cres[k+1]) + 4.3
    ax.text(mx, my, f"$L={b-a}$", ha="center", va="bottom", fontsize=8.2)
ax.set_xlabel(r"$X_i-X_{18}$,  $X_i=\exp(\sqrt{\log t_i})$", fontsize=8.2)
ax.set_ylabel("height above window chord ($10^{-3}$)")
ax.set_title(r"(a) Actual hull, $A_1(1,1/2)$, $z\leq 3\cdot10^4$", fontsize=9.2)
ax.set_ylim(-2, max(res) + 13)
ax.legend(fontsize=8.2, loc="lower right", frameon=True, edgecolor="0.75")
ax.grid(True, ls=":", lw=0.35, color="0.8")

# ===========================================================================
# Panel (b): zoom on one actual contact a_38: two adjacent hull chords
# ===========================================================================
lo2, hi2 = 30, 39  # zero-based states -> manuscript vertices 31..40
x0, x1, y0, y1 = X[lo2], X[hi2], Y[lo2], Y[hi2]
slope2 = (y1 - y0) / (x1 - x0)
ax = axes[1]
idx2 = list(range(lo2, hi2 + 1))
xs_b = [float(X[i] - X[lo2]) for i in idx2]
res2 = [float((Y[i] - (y0 + slope2 * (X[i] - x0))) * 1000) for i in idx2]
ax.plot(xs_b, res2, "-", color="0.55", lw=0.55, marker="o", ms=2.4,
        mfc="white", mec="0.55", mew=0.6, label="CA states / elementary edges")
c1, c, c2 = 30, 37, 39
pts = [c1, c, c2]
pxs = [float(X[i] - X[lo2]) for i in pts]
rpts = [float((Y[i] - (y0 + slope2 * (X[i] - x0))) * 1000) for i in pts]
ax.plot(pxs, rpts, color="black", lw=1.4, marker="o", ms=4.0, mfc="black",
        label="two adjacent hull chords")
ax.annotate(r"$a_{31}$", xy=(pxs[0], rpts[0]), xytext=(-2, 11), textcoords="offset points",
            ha="center", va="bottom", fontsize=7.8)
ax.annotate(r"$a_{38}$ (contact)", xy=(pxs[1], rpts[1]), xytext=(-58, 7), textcoords="offset points",
            ha="left", va="bottom", fontsize=6.6,
            arrowprops=dict(arrowstyle="->", lw=0.5, shrinkA=2, shrinkB=2))
ax.annotate(r"$a_{40}$", xy=(pxs[2], rpts[2]), xytext=(8, -3), textcoords="offset points",
            ha="left", va="top", fontsize=7.8)
muL = float((Y[c] - Y[c1]) / (X[c] - X[c1]))
muR = float((Y[c2] - Y[c]) / (X[c2] - X[c]))
H38 = float((c + 1) * (mp.log(muL) - mp.log(muR)))
text_box = (
    rf"left chord slope $\mu_L={muL:.4f}$" "\n"
    rf"right chord slope $\mu_R={muR:.4f}$" "\n"
    r"$H_{38}=38\,\log(\mu_L/\mu_R)$" "\n"
    rf"$={H38:.3f}$"
)
ax.text(0.98, 0.04, text_box, transform=ax.transAxes, ha="right", va="bottom", fontsize=8.2,
        bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="0.7", lw=0.5))
ax.set_xlabel(r"$X_i-X_{31}$", fontsize=8.2)
ax.set_ylabel(r"height above chord $a_{31}a_{40}$ ($10^{-3}$)", fontsize=8.4)
ax.set_title(r"(b) One contact: adjacent chords and $H_{38}$", fontsize=9.2)
ax.set_xlim(min(xs_b) - 0.04, max(xs_b) + 0.14)
ax.set_ylim(min(res2) - 3, max(res2) + 4.5)
ax.legend(fontsize=7.0, loc="upper left", frameon=True, edgecolor="0.75")
ax.grid(True, ls=":", lw=0.35, color="0.8")

# ===========================================================================
# Panel (c): representative (m,n)=(1,2) contact a_5435, triangular weights
# ===========================================================================
states2 = data[100000]["states"]
X2 = [mp.exp(mp.sqrt(s["u"])) for s in states2]
Y2 = [s["rho"] for s in states2]
hull2 = mf.upper_hull(X2, Y2)

ci = 5434  # zero-based state index of manuscript contact a_{5435}
pos = hull2.index(ci)
left, right = hull2[pos - 1], hull2[pos + 1]  # states 5433 and 5436
skip = ci + 1
mub = (Y2[right] - Y2[left]) / (X2[right] - X2[left])
SCALE = mp.mpf(10) ** 8

def resid_c(s):
    return float(SCALE * (Y2[s] - (Y2[left] + mub * (X2[s] - X2[left]))))

k_prev, k_contact, k_skip, k_next = left + 1, ci + 1, skip + 1, right + 1
ks = [k_prev, k_contact, k_skip, k_next]
ys_c = [resid_c(s) for s in [left, ci, skip, right]]

# right supporting chord contact -> next, evaluated at the skipped CA state
t_skip = (X2[skip] - X2[ci]) / (X2[right] - X2[ci])
y_chord_skip = float(SCALE * (
    Y2[ci] + t_skip * (Y2[right] - Y2[ci])
    - (Y2[left] + mub * (X2[skip] - X2[left]))
))

q = [states2[k]["prime"] for k in range(left + 1, right + 1)]  # 3 edge primes
g0 = float((q[1] - q[0]) / mp.log(q[0]))
g1 = float((q[2] - q[1]) / mp.log(q[1]))
muL = (Y2[ci] - Y2[left]) / (X2[ci] - X2[left])
muR = (Y2[right] - Y2[ci]) / (X2[right] - X2[ci])
H_meas = float(mp.mpf(k_contact) * (mp.log(muL) - mp.log(muR)))
u = float(states2[ci]["u"])
Kloc = 1.0 - 0.5 / u**0.5 + 0.5 / u
H_pred = g0 - Kloc - 0.5 * (Kloc - g1)

ax = axes[2]
# shaded triangle between the 2-edge right chord and the two elementary edges
ax.fill([k_contact, k_skip, k_next],
        [ys_c[1], ys_c[2], ys_c[3]],
        color="0.88", edgecolor="none", zorder=0)
# supporting chords solid
ax.plot([k_prev, k_contact], [ys_c[0], ys_c[1]], color="black", lw=1.5, zorder=2)
ax.plot([k_contact, k_next], [ys_c[1], ys_c[3]], color="black", lw=1.5, zorder=2)
# elementary non-supporting edges dashed
ax.plot([k_contact, k_skip], [ys_c[1], ys_c[2]], color="0.42", lw=1.0, ls="--", zorder=1)
ax.plot([k_skip, k_next], [ys_c[2], ys_c[3]], color="0.42", lw=1.0, ls="--", zorder=1)
# vertical gap at the skipped state between elementary point and supporting chord
ax.annotate("", xy=(k_skip + 0.10, y_chord_skip), xytext=(k_skip + 0.10, ys_c[2]),
            arrowprops=dict(arrowstyle="<->", lw=0.55, shrinkA=1, shrinkB=1), zorder=3)
# markers: contacts filled, skipped hollow
ax.plot([k_prev, k_contact, k_next], [ys_c[0], ys_c[1], ys_c[3]], "o",
        ms=5.2, mfc="black", mec="black", zorder=4)
ax.plot([k_skip], [ys_c[2]], "o", ms=5.2, mfc="white", mec="black", mew=1.0, zorder=4)
# point labels
ax.annotate(r"$a_{5434}$", (k_prev, ys_c[0]), xytext=(-4, 7), textcoords="offset points",
            ha="right", va="bottom", fontsize=8.4)
ax.annotate(r"$a_{5435}$" + "\n(contact)", (k_contact, ys_c[1]), xytext=(-2, 8),
            textcoords="offset points", ha="center", va="bottom", fontsize=7.4)
ax.annotate(r"$a_{5436}$" + "\n(skipped)", (k_skip, ys_c[2]), xytext=(-4, -9),
            textcoords="offset points", ha="right", va="top", fontsize=7.4)
ax.annotate(r"$a_{5437}$", (k_next, ys_c[3]), xytext=(5, 6), textcoords="offset points",
            ha="left", va="bottom", fontsize=8.4)
# gap and supporting-chord annotations
ax.text(k_skip + 0.16, 0.72, "below chord", ha="left", va="center", fontsize=4.9,
        color="0.25", bbox=dict(fc="white", ec="none", pad=0.2, alpha=0.75))
ax.text(k_skip + 0.10, 1.94, r"$\mu_R$", ha="center", va="bottom", fontsize=7.4,
        bbox=dict(fc="white", ec="none", pad=0.25))
# prime multipliers on edges (s_1,s_2 are the two right-face elementary slopes)
ax.text(k_prev + 0.48, 1.90, r"$\times 52103$", ha="center", va="bottom", fontsize=8.2,
        bbox=dict(fc="white", ec="none", pad=0.3))
ax.text(k_contact + 0.42, 2.05, r"$\times 52121\;(s_1)$", ha="center", va="bottom", fontsize=7.0,
        bbox=dict(fc="white", ec="none", pad=0.3))
ax.text(k_skip + 0.48, -0.48, r"$\times 52127\;(s_2)$", ha="center", va="top", fontsize=7.0,
        bbox=dict(fc="white", ec="none", pad=0.3))
# face-length brackets
ybar = 4.90
ax.annotate("", xy=(k_prev, ybar), xytext=(k_contact, ybar),
            arrowprops=dict(arrowstyle="<->", lw=0.55))
ax.text(0.5 * (k_prev + k_contact), ybar + 0.12, r"$L=1$", ha="center", va="bottom", fontsize=7.7)
ax.annotate("", xy=(k_contact, ybar), xytext=(k_next, ybar),
            arrowprops=dict(arrowstyle="<->", lw=0.55))
ax.text(0.5 * (k_contact + k_next), ybar + 0.12, r"$L=2$", ha="center", va="bottom", fontsize=7.7)
# explanatory text below the geometry
text_block = (
    r"$g_0=(52121-52103)/\log 52103=1.6573,\quad "
    r"g_1=(52127-52121)/\log 52121=0.5524$" "\n"
    r"right chord ($L=2$): $\mu_R\simeq\frac{s_1+s_2}{2}"
    r"\ \Rightarrow\ \log\mu_R\simeq\log s_1+\frac{1}{2}\log\frac{s_2}{s_1}$" "\n"
    r"$K_f(p)=1-\frac{1}{2\sqrt{u}}+\frac{1}{2u}=0.8943,\quad u=\log\log a_{5435}$" "\n"
    rf"first-order (Thm. 1): $H_{{5435}}\simeq g_0-K_f(p)-\frac{{1}}{{2}}\left(K_f(p)-g_1\right)={H_pred:.4f}$" "\n"
    rf"exact supporting margin: $H_{{5435}}=5435\,\log(\mu_L/\mu_R)={H_meas:.4f}$" "\n"
    rf"$|H^{{\rm exact}}-H^{{(1)}}|={abs(H_meas-H_pred):.4f}$ "
    r"(median for $(m,n)=(1,2)$ at $z\leq10^5$: $0.115$)"
)
ax.text(k_prev - 0.48, -1.30, text_block, ha="left", va="top", fontsize=7.85, linespacing=1.25)
ax.text(k_prev - 0.48, -5.20,
        r"$a_i$: $i$-th classical CA number; $\times p$ means $a_{i+1}=p\,a_i$. "
        r"$m_b=(Y_{5437}-Y_{5434})/(X_{5437}-X_{5434})$.",
        ha="left", va="top", fontsize=5.0, color="0.3")
ax.set_xlim(k_prev - 0.55, k_next + 0.78)
ax.set_ylim(-7.00, 6.30)
ax.set_xticks(ks)
ax.set_xlabel("CA index $i$", fontsize=8.4)
ax.set_ylabel(r"$10^8\,[Y_k-Y_{5434}-m_b(X_k-X_{5434})]$", fontsize=7.8)
ax.set_title(r"(c) Representative $L=1,2$ contact and triangular weight", fontsize=9.2)
ax.grid(True, ls=":", lw=0.35, color="0.82")

fig.tight_layout(pad=0.4)
out = Path(__file__).resolve().parent / "ca_anatomy_detailed.pdf"
fig.savefig(out, bbox_inches="tight")
fig.savefig(Path(__file__).resolve().parent / "ca_anatomy_detailed_preview.png", dpi=170, bbox_inches="tight")
print("saved", out)
