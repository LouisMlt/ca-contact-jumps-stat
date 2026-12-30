# Exploratory note: remainder in the clean-block slope expansion

This note is a side investigation for Paper III, not part of `main.tex`.
It concerns the remainder in Theorem 1 (equation (7)) on clean bounded-gap
pairs of first-prime events for the family $A_1(1,1/2)$.

## 1. Notation and exact starting identity

Let $k\in\N^*$ be fixed, let $p<q$ be consecutive untied first-prime events
with no exceptional edge between them, and put
\[
L=\log p,\qquad h=q-p,\qquad t_p=\log n
\]
where $n$ is the CA state immediately before the $p$-event. Let
\[
d=\log p=L,\qquad d'=\log q,\qquad
\Delta_k(w)=\left(1+\frac1w\right)^k-1,
\]
and
\[
M_f(t,d)=\int_0^1 f'(t+sd)\,ds.
\]
The exact identity used in the proof of Theorem 1 is
\[
\log\frac{s_q}{s_p}
=k\log\left(1+\frac1p\right)
+\log\frac{\Delta_k(q)}{\Delta_k(p)}
-\log\frac{\log q}{\log p}
+\log\frac{M_f(t_p,L)}{M_f(t_p+L,\log q)}.
\tag{1}
\]

The theorem retains only
\[
K_f(p)-\frac{q-p}{\log p}.
\]
For $k=1$, $f(t)=\exp(\sqrt{\log t})$, and $h\le C\log p$ (fixed $C$),
multiplying (1) by $p/L$ and expanding all four terms gives
\[
\frac{p}{L}\log\frac{s_q}{s_p}
=K_f(p)-\frac{h}{L}
+\frac{k}{L}-\frac{h}{L^2}
+\left(\frac{p}{t_p}K_f(t_p)-K_f(p)\right)
+O\!\left(\frac{L}{p}\right).
\tag{2}
\]
Here the $t_p$-term comes from the last logarithm of (1). To see (2),
write $g=(\log f')'=-K_f(t)/t$; expanding
$M_f(t_p,d)/M_f(t_p,d')$ at $t_p=t$ gives the main term
$\frac{p}{t_p}K_f(t_p)$. The remaining two terms of the last logarithm are
$O(L/p)$ uniformly because $d,d'\asymp L$ and $t_p\sim p$.

The structural correction of order $1/\log p$ is therefore
\[
C_1(p,q)=\frac{k}{L}-\frac{h}{L^2}
=\frac{kL-h}{L^2}.
\tag{3}
\]
For $k=1$ it vanishes at $h\approx L$ and changes sign across the
logarithmic gap. The next correction in (2),
\[
C_t(p)=\frac{p}{t_p}K_f(t_p)-K_f(p),
\tag{4}
\]
is arithmetic: it measures the discrepancy between the analytical event
coordinate $p$ and the accumulated CA log-size $t_p$. It is not a function
of $p$ alone and should be separated from the smooth pair expansion.

## 2. Numerical check on actual clean pairs

We evaluated (1)--(4) for $k=1$ on all consecutive clean first-prime pairs with
$z\le10^6$ and $h\le5\log p$ (78,046 pairs; 60-digit arithmetic), using
the actual CA states and elementary slopes. Let
\[
R=\frac{p}{L}\log\frac{s_q}{s_p}
-\left(K_f(p)-\frac{h}{L}\right),
\]
$R_1=R-C_1$, and $R_2=R-C_1-C_t$.

| $p$ range | pairs | RMS $R$ | RMS $C_1$ | RMS $R_1$ | RMS $R_2$ | RMS $L/p$ |
|---|---:|---:|---:|---:|---:|---:|
| $p<10^2$ | 11 | 0.0845 | 0.1178 | 0.0406 | 0.0567 | 0.1000 |
| $10^2$--$10^3$ | 124 | 0.0815 | 0.0936 | 0.0231 | 0.0212 | 0.0180 |
| $10^3$--$10^4$ | 1,029 | 0.0830 | 0.0850 | 0.00759 | 0.00363 | 0.00252 |
| $10^4$--$10^5$ | 8,276 | 0.0690 | 0.0692 | 0.00227 | 0.000438 | 0.000326 |
| $10^5$--$10^6$ | 68,606 | 0.0596 | 0.0596 | 0.000710 | 0.0000575 | 0.0000400 |

Over the full range, $\operatorname{corr}(R,C_1)=0.99972$; for $p\ge10^4$ it is $0.99994$, and
$\operatorname{corr}(R-C_1,C_t)=0.973$. The size of $R_2$ is comparable to
$L/p$, as predicted by (2). For $k=2$ and $k=3$, the aggregate $p\ge10^4$ check gives RMS$(R-C_1-C_t)=1.50\times10^{-4}$ and $1.47\times10^{-4}$, against RMS$(L/p)=1.13\times10^{-4}$. The bins below $10^3$ are outside the
range where the smooth expansion is quantitatively accurate.

In particular, the first-order theorem has a slow $O(1/\log p)$ error on
clean bounded-gap pairs, and the sign of that error is controlled
systematically by $h/\log p$ rather than by random prime fluctuations.
This also explains why individual contacts can show accidental cancellation
when the pair residuals and the finite-index factor $i/(p/\log p)$ cancel.

## 3. Assessment: is a refined expansion mathematically substantive?

The correction $C_1=(kL-h)/L^2$ is structural, not a fitted term. It gives a
uniform second-order statement on fixed clean bounded-gap blocks, predicts a
zero locus at $h\approx kL$, and shows why convergence to the first-order
formula can remain slow at numerically accessible primes. That is genuine
mathematical information about the finite-size error.

The correction $C_t$ is arithmetic (a cumulative prime-coordinate
discrepancy). Including it gives better numerical agreement but depends on
the actual CA state $t_p$, not on $p,q$ alone; it is not a clean asymptotic
term one should build a theorem around.

Consequently, a refined expansion could be a short remark or appendix
observation if the manuscript needs to explain finite-size errors or
selection effects. It is **not** needed for the central implication
$K_f(t)\to1\Rightarrow D_N\to0$, does not change any hypothesis, and should
not be inserted automatically. If the only objective is to improve
numerical agreement, the extra algebra is not justified in the article.

## 4. Relation to the Figure 3(c) approximation

The margin approximation used in Figure 3(c),
\[
H_i\simeq g_0-K_f(p)-\frac12\bigl(K_f(p)-g_1\bigr),
\]
is a block-level application of the first-order pair expansion. When
translating pair slopes to the normalized margin, an additional finite
factor $iL/p$ appears between the manuscript index $i$ and the analytical
scale $p/\log p$. On the new representative contact $a_{5435}$
($p=52103$, $L=10.86098$, $i=5435$), $iL/p=1.133$ and the exact margin is
$0.71915$ against the first-order value $0.59203$, an error $0.1271$ close
to the median $0.115$ of the $(m,n)=(1,2)$ configuration. The old
$a_{9152}$ example had $iL/p=1.121$ and pair residuals whose combination
happened to cancel the first-order error to $2\times10^{-5}$; it was
therefore not representative of the configuration.

Reproduction: `python3 paper3/proposals/make_remainder_check.py`.
