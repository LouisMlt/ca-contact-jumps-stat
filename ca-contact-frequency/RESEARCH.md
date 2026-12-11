# Weaker inputs for genuine CA jump frequencies

## Charge an entire long face

Write the completed face as \([u,v]\) and put \(m=v-1-u\) in left-edge indexing. Its first and last elementary slopes satisfy \(s_u\le s_{v-1}\). The reversal estimate thus applies to the single interval \([u,v-1)\). Suppose its gap mass is at most \(\beta m\) and choose a deficit threshold \(\eta>\beta\). Take the positive part of the shortfall below \(\eta\) in every full \(\ell\)-window inside this interval. Each gap is counted at most \(\ell\) times, so the total deficit is at least

\[
\eta(m-\ell+1)-\beta m.
\]

For large \(m\) this is at least \((\eta-\beta)m/2\), hence at least \((\eta-\beta)(v-u)/4\). Charging these masses to disjoint completed faces gives tight edge mass directly from small window deficits. Only the estimates for the two ends of long faces are needed. To prove large-jump frequency, retain a positive fraction of candidate blocks in short completed faces. Those faces can contain only a bounded number of distinct candidate first edges.

For ordinary contact density use the first contact index \(c_J\ge N\). Exactly \(J\) contacts precede \(N\), so \(J\ge Cc_J\) gives \(J\ge CN\). The density and large-jump deductions bypass the maximal inequality, remote-endpoint localization, and terminal-face control. In the one-prime branch a supported edge maps to its own gap, so that frequency transfer needs no tightness premise.

## Reduce the analytic requirement to one upper-tail first moment

Let \(L=\log X\). Fix \(\eta<\eta_1\) and a fixed \(\kappa>0\) with \(c(\eta_1+\kappa)<1\). For fixed \(\ell\) and late \(X\), a crowded first prime \(p\) has \(\ell\) following primes within \(\eta_1\ell L\). Use each integer start \(m\) with \(0<p-m\le\lfloor\kappa\ell L\rfloor\). The enlarged window of width \((\eta_1+\kappa)\ell L\) contains at least \(\ell+1\) primes. Each start supplies at most its enlarged prime count \(P\) anchor pairs. For a majorant \(M\ge P\) and \(\mu=c(\eta_1+\kappa)\ell\), put \(a=1-c(\eta_1+\kappa)>0\). On \(M\ge\ell\),

\[
a^2\ell M \le (M-\mu)^2.
\]

Under (M0), the total number of pairs is \(O(X)\) as \(X\to\infty\) with \(\ell\) fixed, with a constant independent of large \(\ell\). Each crowded prime supplies \(\asymp\ell L\) pairs. A boundary strip of width \(O_\ell(L)\) costs \(o(X/L)\) primes. The upper crowded-anchor density is therefore \(O(1/\ell)\), improving the draft's \(O(1/\sqrt\ell)\). Lean checks the pointwise inequality, the upper-tail first moment from (M0), and the finite anchor-pair count. The transfer from normalized threshold gaps to prime windows and from dyadic to CA prefixes remains a paper deduction.

More generally, let \(P_t\) count primes in a window of width \(t\log X\) and average over starts in \((X,2X]\). The unweighted branch only needs one \(r>0\) with \((1-\alpha)r<1\) and

\[
\liminf_{t\to\infty}\,\limsup_{X\to\infty}
\frac{\mathbb E_X[P_t\,1_{P_t\ge rt}]}{t}=0 .
\]

Choose \(1-\alpha<\eta<\eta_1\) and \(\kappa>0\) with \(r(\eta_1+\kappa)<1\). Along a sequence of eligible real widths \(t\), round \(\ell=\lfloor t/(\eta_1+\kappa)\rfloor\) down. The enlarged prime window fits inside \(P_t\), and its forced \(\ell+1\) primes exceed \(rt\) eventually. This gives the same pair bound from a first-moment tail estimate alone. The one-prime branch still needs weighted exterior control. A sufficient bound is a summable tail on geometric radii with constants uniform in the isolation weight chosen after fixing the guard.

Ordinary positive contact density needs just one sufficiently small deficit mean at some fixed window length. To prove positive lower frequency for every large-jump threshold this way, arbitrarily small deficit means are used because the candidate lower frequencies may shrink with \(M\).

## Remove the tie-cardinality theorem from the elementary reduction

This is a paper-level replacement for the six-exponentials step. Lean checks the abstract log-width bound in `tied_adjacent_log_width`.

At a common CA parameter \(\epsilon\), each tied prime has exactly two consecutive maximizing exponent choices by strict monotonicity of its critical values. The tied maximizers take the form \(A\prod_{p\in S}p\), where \(S\) is a subset of the tied primes. For any successive sorted values \(a<b\), delete one chosen prime from \(b\) to get a maximizing value \(b/p<b\). Thus \(b/p\le a\). All tied primes satisfy \(p\le z\) since the first critical value is \(\phi(p)\ge\epsilon=\phi(z)\) and \(\phi\) decreases. This gives \(b/a\le z\) at any tie multiplicity.

The exceptional count can absorb an arbitrary fixed power loss. For \(X\ge2\), every tied pair \((p,r)\) at a threshold coordinate at most \(X\) satisfies

\[
\frac{1}{2X\log X}\le \phi(X)\le\epsilon
=\frac{\log(1+1/(p+\cdots+p^r))}{\log p}
\le\frac{1}{p^r\log p}.
\]

Thus \(p^r\le Y=2X\log X/\log 2\). For a fixed \(r\), the critical value strictly decreases with \(p\), so a tie has at most one pair of each \(r\). For any fixed \(Q>2\), there are at most \(Q\) tied primes smaller than \(Q\), and ties at larger primes have \(r\le\log Y/\log Q\). A tie therefore has at most \(Q+\log Y/\log Q\) primes and at most \(2^QY^{\log 2/\log Q}\) states. Every nonsimple threshold contains a pair with \(r\ge2\), since different first critical values cannot coincide. There are at most \(\lfloor\sqrt{Y}\rfloor\lfloor\log Y/\log2\rfloor\) higher pairs. Choosing \(Q\) large proves that the number of exceptional edges through \(X\) is \(O_\nu(X^{1/2+\nu})\) for each fixed \(\nu>0\). This suffices for fixed observation windows and the CA-index asymptotic. Lean separately proves negligibility of spoiled integer starts at logarithmic widths from the public higher-critical-pair estimate.

## What can lower the boundary

The fourth-order unmarked moment of the squared divisor majorant requires \(4\sigma<1\). The weighted variant requires \(2\tau+4\sigma<1\). The variational bound \(c\sigma\ge1\) gives \(c>4\), and \(c(1-\alpha)<1\) then forces \(\alpha>3/4\). Lean checks this implication in `support_budget_implies_alpha_bound`. The unweighted variance uses all four factors, so omitting the guard alone leaves the same boundary.

Global support only compares chord slopes. The checked example `supporting_edge_can_fail_slope_order` has successive slopes \(2,6,3,1,1,\ldots\), where the third edge supports globally despite the first slope lying below it. Control of obstructing secants could require fewer exclusions. A large gap on one side supplies no bound for the opposite side, and an unweighted estimate alone can lose its force on a rare weighted guard event.
