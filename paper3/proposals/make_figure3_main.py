#!/usr/bin/env python3
"""Simplified main-text Figure 3: contact anatomy for A_1(1,1/2)."""
import importlib.util
from pathlib import Path

import mpmath as mp
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
spec = importlib.util.spec_from_file_location("mf", ROOT / "scripts" / "make_figure2.py")
mf = importlib.util.module_from_spec(spec); spec.loader.exec_module(mf)
mp.mp.dps = 60
data = mf.compute(60)

plt.rcParams.update({
    "font.family": "serif", "mathtext.fontset": "cm", "font.size": 8,
    "axes.linewidth": 0.6, "xtick.major.width": 0.5, "ytick.major.width": 0.5,
    "pdf.fonttype": 42, "ps.fonttype": 42,
})

fig = plt.figure(figsize=(7.2, 5.7))
gs = fig.add_gridspec(2, 2, height_ratios=[1.0, 1.12], hspace=0.42, wspace=0.30,
                      left=0.09, right=0.985, top=0.955, bottom=0.09)
ax_a = fig.add_subplot(gs[0, 0])
ax_b = fig.add_subplot(gs[0, 1])
ax_c = fig.add_subplot(gs[1, 0])
ax_note = fig.add_subplot(gs[1, 1]); ax_note.axis("off")

# Panel (a): unchanged actual hull window.
states = data[30000]["states"]
X = [mp.exp(mp.sqrt(s["u"])) for s in states]
Y = [s["rho"] for s in states]
hull = mf.upper_hull(X, Y)
lo, hi = 17, 52
contacts = [i for i in hull if lo <= i <= hi]
x0, x1, y0, y1 = X[lo], X[hi], Y[lo], Y[hi]
base_slope = (y1 - y0) / (x1 - x0)
idx = list(range(lo, hi + 1))
xs_a = [float(X[i] - X[lo]) for i in idx]
res = [float((Y[i] - (y0 + base_slope * (X[i] - x0))) * 1000) for i in idx]
cxs = [float(X[i] - X[lo]) for i in contacts]
cres = [float((Y[i] - (y0 + base_slope * (X[i] - x0))) * 1000) for i in contacts]
ax_a.plot(xs_a, res, "o", ms=2.3, mfc="white", mec="0.55", mew=0.6, label="CA states")
ax_a.plot(cxs, cres, color="black", lw=1.0, marker="o", ms=3.2, mfc="black", label="upper hull / contacts")
for k, (a, b) in enumerate(zip(contacts, contacts[1:])):
    ax_a.text(0.5 * (cxs[k] + cxs[k+1]), 0.5 * (cres[k] + cres[k+1]) + 4.0,
              f"$L={b-a}$", ha="center", va="bottom", fontsize=5.8)
ax_a.set_xlabel(r"$X_i-X_{18}$,  $X_i=\exp(\sqrt{\log t_i})$", fontsize=7.0)
ax_a.set_ylabel(r"height above window chord ($10^{-3}$)", fontsize=7.0)
ax_a.set_title(r"(a) Actual hull, $z\leq3\cdot10^4$", fontsize=8.2)
ax_a.set_ylim(-2, max(res) + 13)
ax_a.legend(fontsize=5.6, loc="lower right", frameon=True, edgecolor="0.75")
ax_a.grid(True, ls=":", lw=0.35, color="0.8")

# Panel (b): unchanged zoom on a_38.
lo2, hi2 = 30, 39
x0, x1, y0, y1 = X[lo2], X[hi2], Y[lo2], Y[hi2]
slope2 = (y1 - y0) / (x1 - x0)
idx2 = list(range(lo2, hi2 + 1))
xs_b = [float(X[i] - X[lo2]) for i in idx2]
res2 = [float((Y[i] - (y0 + slope2 * (X[i] - X[lo2]))) * 1000) for i in idx2]
ax_b.plot(xs_b, res2, "-", color="0.55", lw=0.55, marker="o", ms=2.3,
          mfc="white", mec="0.55", mew=0.6, label="CA states / elementary edges")
c1, c, c2 = 30, 37, 39
pts = [c1, c, c2]
pxs = [float(X[i] - X[lo2]) for i in pts]
rpts = [float((Y[i] - (y0 + slope2 * (X[i] - X[lo2]))) * 1000) for i in pts]
ax_b.plot(pxs, rpts, color="black", lw=1.4, marker="o", ms=3.8, mfc="black",
          label="two adjacent hull chords")
ax_b.annotate(r"$a_{31}$", xy=(pxs[0], rpts[0]), xytext=(-2, 10), textcoords="offset points",
              ha="center", va="bottom", fontsize=6.4)
ax_b.annotate(r"$a_{38}$ (contact)", xy=(pxs[1], rpts[1]), xytext=(-55, 7), textcoords="offset points",
              ha="left", va="bottom", fontsize=6.2,
              arrowprops=dict(arrowstyle="->", lw=0.5, shrinkA=2, shrinkB=2))
ax_b.annotate(r"$a_{40}$", xy=(pxs[2], rpts[2]), xytext=(7, -3), textcoords="offset points",
              ha="left", va="top", fontsize=6.4)
muL = float((Y[c] - Y[c1]) / (X[c] - X[c1]))
muR = float((Y[c2] - Y[c]) / (X[c2] - X[c]))
H38 = float((c + 1) * (mp.log(muL) - mp.log(muR)))
ax_b.text(0.97, 0.05,
          rf"$\mu_L={muL:.4f}$, $\mu_R={muR:.4f}$" "\n"
          rf"$H_{{38}}=38\log(\mu_L/\mu_R)={H38:.3f}$",
          transform=ax_b.transAxes, ha="right", va="bottom", fontsize=5.9,
          bbox=dict(boxstyle="round,pad=0.25", fc="white", ec="0.7", lw=0.5))
ax_b.set_xlabel(r"$X_i-X_{31}$", fontsize=7.0)
ax_b.set_ylabel(r"height above chord $a_{31}a_{40}$ ($10^{-3}$)", fontsize=7.0)
ax_b.set_title(r"(b) One contact: adjacent chords and $H_{38}$", fontsize=8.2)
ax_b.set_xlim(min(xs_b) - 0.04, max(xs_b) + 0.14)
ax_b.set_ylim(min(res2) - 3, max(res2) + 4.5)
ax_b.legend(fontsize=5.4, loc="upper left", frameon=True, edgecolor="0.75")
ax_b.grid(True, ls=":", lw=0.35, color="0.8")

# Panel (c): simplified representative (1,2) contact geometry.
states2 = data[100000]["states"]
X2 = [mp.exp(mp.sqrt(s["u"])) for s in states2]
Y2 = [s["rho"] for s in states2]
hull2 = mf.upper_hull(X2, Y2)
ci = 5434
pos = hull2.index(ci)
left, right = hull2[pos - 1], hull2[pos + 1]
skip = ci + 1
mub = (Y2[right] - Y2[left]) / (X2[right] - X2[left])
SCALE = mp.mpf(10) ** 8
def resid_c(s):
    return float(SCALE * (Y2[s] - (Y2[left] + mub * (X2[s] - X2[left]))))
k_prev, k_contact, k_skip, k_next = left + 1, ci + 1, skip + 1, right + 1
ys = [resid_c(s) for s in (left, ci, skip, right)]
q = [states2[k]["prime"] for k in range(left + 1, right + 1)]
muL2 = (Y2[ci] - Y2[left]) / (X2[ci] - X2[left])
muR2 = (Y2[right] - Y2[ci]) / (X2[right] - X2[ci])
H_meas = float(mp.mpf(k_contact) * (mp.log(muL2) - mp.log(muR2)))
u = float(states2[ci]["u"])
Kloc = 1.0 - 0.5 / u**0.5 + 0.5 / u
g0 = float((q[1] - q[0]) / mp.log(q[0])); g1 = float((q[2] - q[1]) / mp.log(q[1]))
H_pred = g0 - Kloc - 0.5 * (Kloc - g1)

ax_c.fill([k_contact, k_skip, k_next], [ys[1], ys[2], ys[3]], color="0.88", edgecolor="none", zorder=0)
ax_c.plot([k_prev, k_contact], [ys[0], ys[1]], color="black", lw=1.5, zorder=2)
ax_c.plot([k_contact, k_next], [ys[1], ys[3]], color="black", lw=1.5, zorder=2)
ax_c.plot([k_contact, k_skip], [ys[1], ys[2]], color="0.42", lw=1.0, ls="--", zorder=1)
ax_c.plot([k_skip, k_next], [ys[2], ys[3]], color="0.42", lw=1.0, ls="--", zorder=1)
ax_c.plot([k_prev, k_contact, k_next], [ys[0], ys[1], ys[3]], "o", ms=5.0, mfc="black", mec="black", zorder=4)
ax_c.plot([k_skip], [ys[2]], "o", ms=5.0, mfc="white", mec="black", mew=1.0, zorder=4)
ax_c.annotate(r"$a_{5434}$", (k_prev, ys[0]), xytext=(-4, 6), textcoords="offset points", ha="right", va="bottom", fontsize=6.2)
ax_c.annotate(r"$a_{5435}$" + "\n(contact)", (k_contact, ys[1]), xytext=(-2, 7), textcoords="offset points", ha="center", va="bottom", fontsize=6.0)
ax_c.annotate(r"$a_{5436}$" + "\n(skipped)", (k_skip, ys[2]), xytext=(-4, -8), textcoords="offset points", ha="right", va="top", fontsize=6.0)
ax_c.annotate(r"$a_{5437}$", (k_next, ys[3]), xytext=(5, 5), textcoords="offset points", ha="left", va="bottom", fontsize=6.2)
ax_c.text(k_prev + 0.48, 1.95, r"$\times52103$", ha="center", va="bottom", fontsize=5.8,
          bbox=dict(fc="white", ec="none", pad=0.25))
ax_c.text(k_contact + 0.42, 2.10, r"$\times52121$", ha="center", va="bottom", fontsize=5.6,
          bbox=dict(fc="white", ec="none", pad=0.25))
ax_c.text(k_skip + 0.48, -0.42, r"$\times52127$", ha="center", va="top", fontsize=5.6,
          bbox=dict(fc="white", ec="none", pad=0.25))
ybar = 4.85
ax_c.annotate("", xy=(k_prev, ybar), xytext=(k_contact, ybar), arrowprops=dict(arrowstyle="<->", lw=0.55))
ax_c.text(0.5 * (k_prev + k_contact), ybar + 0.10, r"$L=1$", ha="center", va="bottom", fontsize=6.2)
ax_c.annotate("", xy=(k_contact, ybar), xytext=(k_next, ybar), arrowprops=dict(arrowstyle="<->", lw=0.55))
ax_c.text(0.5 * (k_contact + k_next), ybar + 0.10, r"$L=2$", ha="center", va="bottom", fontsize=6.2)
ax_c.set_xlim(k_prev - 0.55, k_next + 0.65)
ax_c.set_ylim(-1.25, 5.55)
ax_c.set_xticks([k_prev, k_contact, k_skip, k_next])
ax_c.set_xlabel("CA index $k$", fontsize=7.0)
ax_c.set_ylabel(r"$10^8[Y_k-Y_{5434}-m_b(X_k-X_{5434})]$", fontsize=6.4)
ax_c.set_title(r"(c) Representative $(m,n)=(1,2)$ contact", fontsize=8.2)
ax_c.grid(True, ls=":", lw=0.35, color="0.82")

note = (
    r"Filled markers: contacts; hollow marker: skipped state." "\n"
    r"Solid segments: supporting chords; dashed: elementary edges." "\n\n"
    r"The right face has length $2$: its chord averages $s_1,s_2$," "\n"
    r"so the second internal gap enters with weight $\frac{1}{2}$." "\n\n"
    rf"exact: $H_{{5435}}=5435\log(\mu_L/\mu_R)={H_meas:.4f}$" "\n"
    rf"first-order: $H^{{(1)}}_{{5435}}=g_0-K_f-\frac{{1}}{{2}}(K_f-g_1)={H_pred:.4f}$" "\n\n"
    r"$m_b=(Y_{5437}-Y_{5434})/(X_{5437}-X_{5434})$;" "\n"
    r"detailed arithmetic and error statistics: Appendix A."
)
ax_note.text(0.02, 0.96, note, transform=ax_note.transAxes, ha="left", va="top",
             fontsize=6.8, linespacing=1.45)

out = ROOT / "figures" / "figure3_contacts.pdf"
fig.savefig(out, bbox_inches="tight")
fig.savefig(HERE / "figure3_contacts_preview.png", dpi=180, bbox_inches="tight")
print("saved", out)
