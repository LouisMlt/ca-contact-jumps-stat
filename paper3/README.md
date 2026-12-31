# Paper III working manuscript (v0.5)

- `main.tex`, `main.pdf` — revised manuscript, **24 pages**: concise main text (pp. 1–15) plus Appendices A–D (pp. 16–24). The main text keeps the unconditional theorem $K_f(t)\to1\Rightarrow D_N\to0$ central, uses simplified Figures 1–2, and moves detailed numerics, the second-order slope expansion, the Lean comparison, and the conditional/near-critical model to appendices. `main_v0.4.tex` is the previous 17-page version; `main_v0.3.tex` is older.
- `figures/figure3_contacts.pdf` — simplified main-text contact anatomy. Panels (a),(b) are the accepted actual-hull panels; panel (c) is the simplified representative $(m,n)=(1,2)$ contact $a_{5435}$.
- `figures/figure4_critical_main.pdf` — simplified main-text figure for critical curvature, mean-margin collapse and contact sparsity through $z\le3\cdot10^7$.
- `proposals/ca_anatomy_detailed.pdf` — detailed Figure 3 version retained in Appendix A (landscape), with full panel-(c) arithmetic and error statistics.
- `proposals/figure4_critical_detailed.pdf` — detailed Figure 4 version retained in Appendix A, including ratio subpanel and terminal-vertex diagnostic.
- `proposals/figure4_critical_data.npz` — full recorded numerical series behind Figure 4 ($N,z,u,K_f,C,D_N,\overline H_N$, terminal-included diagnostics), through $z\le3\cdot10^7$ ($1{,}858{,}993$ CA states, 55-digit arithmetic).
- `proposals/figure4_critical_summary.json` — cutoff summary printed as Table 2 in Appendix A.
- `figure2.pdf`, `numerics_summary.json` — original four-panel prefix computations and counts, retained in Appendix A and reproduced by `scripts/make_figure2.py`.
- `proposals/figure4_validation.pdf` — legacy exploratory predicted-versus-measured scatter, retained in the repository but not included in the manuscript.
- `proposals/REMAINDER_NOTE.md` — working note for the second-order clean-pair expansion; the rigorous manuscript version is Appendix B (Lemma 7).
- `LEAN_CROSSWALK.md` — declaration-level comparison with Lean branch `paper-iii-critical` at `c17d689`; summarized in Appendix C.
- `NOTATION.md` — notation audit against Papers I and II.

Canonical figure/data scripts:

```sh
cd paper3
latexmk -pdf main.tex
python3 scripts/make_figure2.py                       # original prefix figure + counts
python3 proposals/make_figure3_main.py                # simplified main Figure 1
python3 proposals/make_ca_anatomy_detailed.py         # detailed Appendix Figure 5
python3 proposals/make_figure4_critical_detailed.py   # ~1 min; detailed figure + NPZ data + JSON
python3 proposals/make_figure4_main.py                # simplified main Figure 2 (uses the NPZ)
python3 proposals/make_remainder_check.py             # Appendix B numerical table
python3 proposals/scan_event_ties.py                  # ~1 min; event-coordinate tie scan through z<=3e7
python3 proposals/scan_collinear_hulls.py             # ~1 min; collinear-vertex invariance check
```

Legacy proposal scripts/files (`make_ca_anatomy.py`, `make_figure4_critical.py`, `local_maxima_demo.py`, `curvature_phase.*`, `mechanism.*`) are retained for provenance; the canonical manuscript assets are those listed above. All numerical results, data and scripts are committed to GitHub with this revision. The event builder records one state per generated event; `scan_event_ties.py` documents the numerical tie scan and its limitation (it is not a proof that exact tied levels are absent). `scan_collinear_hulls.py` verifies that retaining collinear intermediate vertices leaves the hull vertex set unchanged through z<=3e7.
