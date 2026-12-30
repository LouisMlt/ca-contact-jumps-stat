# Notation reconciliation: Papers I, II and III

Reference versions used:
- Paper I: `ca-contact-jumps`, Hexagon 2612.07269v1, source `Paper_I.tex` (checksummed copy in `.scratch/hexagon/p1`).
- Paper II: `ca-contact-jumps-stat`, Hexagon 2612.07311v1, source `Paper_II.tex`.
- Paper III: this directory, working revision v0.3.

## Shared notation kept identical

| Object | Paper I | Paper II | Paper III v0.3 |
|---|---|---|---|
| Reference and tail | $n_*=55440$, $D$ | same | same |
| CA states, orders | $a_i$, $k\in\N^*$, $\alpha\in]0,1[$, $\delta=1-\alpha$ | same | same |
| Log coordinates | $t_i=\log a_i$, $R_i=\log\rho(a_i)$ | same | same |
| Transition threshold and coordinate | $F(p,a)$ (exponent letter $a$), $\phi(z)$ | $F(p,b)$, $\phi(z)$ | **$F(p,b)$, $\phi(z)$** |
| Abscissa and ordinate | $X(n)=(\log n)^\alpha$, $Y(n)=\rho(n)^k$ | same | $X(n)=f(t(n))$, $Y(n)=\rho(n)^k$; power case recovers I/II |
| Elementary slopes and secants | $s_i$, $\ell_i$, $r_i$ | same, plus $\ell_{i,R},r_{i,R}$ | same |
| Normalized margin | — | $H_i=i(\log\ell_i-\log r_i)_+$, $H_{i,R}=(Z_{i,R})_+$ | same |
| Contact indicators and density | $I_i$, $D_N$ | $I_i$, $D_N$ | same |
| Face lengths and jumps | $b_j=a_{c_j}$, $L_j$, $W_j=\omega(b_{j+1}/b_j)$ | same | same |
| Exceptional edges | — | $E_j$ in Paper II (13) | $E_j$ kept (13) |
| Bilateral model | — | $P_R(\delta),Q_R(\delta),Z_R,d_R(\delta),q_R(\delta),p_m(\delta)$ | same |
| Operators | — | $\Prob,\E,\Exp,\Law$; $\cal CA$ | same, plus $\XA$ |

French notation is used throughout: $\N^*$, $\R$, $]0,1[$, $]1,+\infty[$, $[0,1[$, $]0,1]$.

## Conflicts found and resolved in Paper III v0.3

1. **$F(p,b)$ versus profile $F(u)$.** Paper I/II use $F(p,b)$ (with $a$ in Paper I) for the classical threshold. Paper III v0.2 instead wrote $\Phi(p,b)$ and used $F(u)$ for the abscissa profile. We restored $F(p,b)$ and renamed the profile
   $$f(t)=\psi(u),\qquad u=\log t.$$
   Thus $h(u)=k e^{k\gamma}u^{k-1}/\psi'(u)$ and $\psi',\psi''$ replace $F',F''$ in \S6.

2. **$E=e^\gamma$ versus $E_j$.** v0.2 introduced $E=e^\gamma$ while Paper II (13) uses $E_j$ for exceptional numerical edges. We removed the carrier $E$ and write $e^\gamma$, $e^{k\gamma}$, $e^{(k-1)\gamma}$ as in Papers I/II; $E_j$ remains the exceptional-edge count.

3. **Decay rate $d(u)$ versus model $d_R(\delta)$.** The logarithmic decay rate in \S6 is now
   $$\Lambda(u)=-\frac{d}{du}\log h(u)=\frac{\psi''(u)}{\psi'(u)}-\frac{k-1}{u},$$
   with $\Lambda_A,\Lambda_Q$. This avoids collision with the model contact probability $d_R(\delta)$.

4. **Chebyshev function $\theta$ versus $\vartheta$.** Paper I writes $\theta(x)=\sum_{p\le x}\log p$; Paper II has one occurrence of $\vartheta$. Paper III now uses $\theta$ as in Paper I. The free $\theta\in]0,1[$ in the proof of Theorem 5 was renamed $\tau$.

5. **$P_k$ and the unrestricted hull.** The text now consistently distinguishes Musin's restricted maximum-preserving set $P_k$ from the unrestricted upper contact set $U_k^{\mathrm{hull}}=C_{k,f}$ ($f(t)=(\log t)^k$). We have $P_k\subseteq U_k^{\mathrm{hull}}$, with equality under RH by Proposition 1.

## Suggested Paper II v2 notation edits

If a v2 of Paper II is prepared, only two cosmetic alignments are needed for exact consistency with Paper I/III:
- change its single `\vartheta` to `\theta` for the Chebyshev function;
- optionally mention that Paper I writes $F(p,a)$ and Papers II/III write $F(p,b)$ for the same threshold (the definition is identical).

No symbol in Paper II changes its meaning.
