# Paper II analytic premises

The mathematical formulations below follow manuscript v1.1. External mathematical results in the Lean projects are ordinary theorem arguments. The audited kernel dependencies are `propext`, `Classical.choice` and `Quot.sound`. [Exact arithmetic declarations](ca-contact-frequency/reports/declarations-and-axioms.log)

## Classical arithmetic and PG

| Input | Mathematical content and use |
|---|---|
| Prime number theorem | $\pi(x)\sim x/\log x$ and the equivalent Chebyshev form $\vartheta(x)\sim x$. Gives the threshold-index and log-abscissa asymptotics, the unit threshold-gap mean, and the window-prefix conversions. |
| Classical tie multiplicity | A fixed positive critical level contains at most two exponent events $(p,b)$. The individual thresholds are strictly decreasing in $b$ at a fixed prime. Three equal events at different primes violate the six exponentials theorem, since the logarithms of the three primes are rationally independent, the level is irrational and all three corresponding prime powers are rational. Manuscript v1.1 §2 cites Lang's *Introduction to Transcendental Numbers* and Erdős–Nicolas, *Répartition des nombres superabondants*, Proposition 4. |
| Mertens' product theorem | $\prod_{p\le x}(1-1/p)^{-1}\sim e^\gamma\log x$. Supplies the ordinate factor in the full slope asymptotic and hence margin conservation. |
| **PG** | Enumerate the primes as $p_j$ and set $g_j=(p_{j+1}-p_j)/\log p_j$. For every fixed $r\ge 1$, $n^{-1}\sum_{j=1}^n\delta_{(g_j,\dots,g_{j+r-1})}$ converges weakly to $\operatorname{Exp}(1)^{\otimes r}$. This is an unproved hypothesis for the exact arithmetic limits. The radius is fixed while the sample grows. |

The classical CA optimizer, complete enumeration, contact uniqueness and divisibility used in the arithmetic deductions come from the pinned all-ties baseline. [Paper I source](https://github.com/LouisMlt/ca-contact-jumps/tree/7e68dcda685b774c8b26d635eadc74e3e00c1a47) · [Erdős–Nicolas](https://doi.org/10.24033/bsmf.1793)

`ClassicalCAMaxMultiplicityBound B` bounds the size of every finite collection of maximizers at any one positive parameter by $B$. The classical two-event bound gives $B=4$: each critical event gives at most two exponent choices, and all remaining exponents are fixed. `PrimeRankAsymptotic` states $j/(p_j/\log p_j)\to1$ using zero-based ranks. The Lean threshold-gap transfer takes these forms of the classical inputs together with `CAThresholdScales` and `PrimeGapProductHypothesis`. A simple first-prime edge has no other event at its level, which makes the rank map injective on the clean roots. [Alignment and threshold-gap declarations](ca-contact-frequency/reports/ca-window-alignment-declarations.log)

## Mastrostefano's prime-window input

For every fixed integer $m\ge0$, there is $\lambda_0(m)>0$ such that for every fixed $0<\lambda<\lambda_0(m)$ there exist $c(m,\lambda)>0$ and $X_0(m,\lambda)$ with

$$
\#\{n\in\mathbb N:1\le n\le X,\ \#([n,n+\lambda\log n]\cap\mathbb P)=m\}\ge c(m,\lambda)X
\quad(X\ge X_0).
$$

Theorem 1.1 gives this eventual lower bound for each such $m,\lambda$ using the closed windows in its definition (1.1). Replacing $1\le n\le X$ by the Lean prefix convention changes at most two starts, and the real upper endpoint can be floored when counting integer primes. The width and the lower density may depend on $m$, and the cutoff may depend on both $m$ and the width. The source supplies a positive proportion of starts. Lean proves the transfer from its published prime-window formulation to a positive lower frequency of actual consecutive CA blocks. It removes integer windows intersecting higher critical levels and uses a logarithmic multiplicity bound on each complete CA prefix. [Transfer and density declarations](ca-contact-frequency/reports/cluster-statistics-declarations.log) [Mastrostefano, Theorem 1.1](https://arxiv.org/abs/1812.11784) · [`MastrostefanoInput`](ca-contact-frequency/CAFrequency/PrimeWindows.lean)

## Weighted prime-pair input for the coefficient 3.454

Let $B=3.454$ and define

$$
c_0=\prod_{p>2}\Bigl(1-\frac1{(p-1)^2}\Bigr),\qquad
S(2n)=2c_0\prod_{\substack{p\mid n\\p>2}}\frac{p-1}{p-2},\qquad S(2n-1)=0.
$$

For each fixed $A>0$ and $\varepsilon>0$, the manuscript uses the bound, uniformly for positive even $h\le(\log X)^A$ at all sufficiently large $X$,

$$
\sum_{\substack{p,\,p+h\ \mathrm{prime}\\p+h\le X}}\log p\,\log(p+h)
\le (B+\varepsilon)S(h)X.
$$

Bazzanella–Languasco–Zaccagnini define $Z(X;2n)$ with both primes at most $X$ in (1). Their Lemma 2 and the following paragraph give $B=3.454$ for $n\le\log^A X$, attributing the result to Fouvry–Grupp. The range stated above for $h=2n$ lies inside that range. The application takes $h<\lfloor t\log X\rfloor$ at fixed $t$ and can use any $A>1$, including for the enlarged endpoint $X+\lfloor t\log X\rfloor$. Converting the weighted bound into an unweighted count only costs a uniform lower logarithmic weight above $X/\log^4 X$ and a small-prime error below it. [Bazzanella–Languasco–Zaccagnini, equations (1)–(2) and Lemma 2](https://arxiv.org/abs/0809.2967) · [Fouvry–Grupp, *On the switching principle in sieve theory*](https://doi.org/10.1515/crll.1986.370.101)

The same reference's Lemma 3 prints a mean of one for $S(n)$ as defined in (2), where the even shift $2n$ carries a factor of two. Lean proves the normalization directly. For a finite set $T$ of odd primes let $b_T=\prod_{p\in T}(p-2)^{-1}$. Its contribution is supported on positive multiples of $2\prod_{p\in T}p$, with asymptotic mean $\frac12\prod_{p\in T}[p(p-2)]^{-1}$. Those means form a summable family with sum $1/(2c_0)$ by expansion of the Euler product, and they dominate the finite prefix contributions. Dominated convergence gives $N^{-1}\sum_{h<N}S(h)\to1$. Thus the mean over even shifts is two and the triangular sum over all shifts is asymptotic to $H^2/2$. Counting ordered pairs contributes a separate factor of two to the factorial second moment. Odd shifts have at most one pair involving the prime 2.

`FouvryGruppPrimePairInput` specializes the displayed bound to even $h\le(\log X)^2$. From this premise and PNT, Lean proves the prime-count second-moment and nonempty-window estimates. With the classical CA objects and scales it proves the truncated-gap limit bound and the density bound at $B=3.454$. [Exact types and kernel audit](ca-contact-frequency/reports/quantitative-density-declarations.log)

## Sieve inputs for the frequency theorems

The theorem `ca_density_and_large_jumps_of_prime_window_inputs` takes `ThresholdReversalBound`, `CrowdedWindowsRare`, `MastrostefanoInput`, and `CleanWindowAccounting` in addition to the sequence and parameter data. The prime-quotient zero-skip theorem takes `ReversalEndpointsLocated` and `UniformlyLocallyOrdered` along with the threshold and crowding premises. In `UniformlyLocallyOrdered` the positive density constant is chosen before the fixed guard radius and the eventual cutoff may depend on the radius. The source also exposes `UnweightedMajorantMoment`. For each fixed positive width $t$ a majorant has dyadic mean squared deviation from $ct$ tending to $Kt$, with constants $c,K$ common to the widths. [Exact inputs and analytic references](ca-contact-frequency/EXTERNAL_INPUTS.md) · [Declaration types](ca-contact-frequency/reports/declarations-and-axioms.log)

The project encodes the unweighted analytic premise as `FourthMomentSieve`. For every $c_0>4$ it supplies $0<c<c_0$ and $K≥0$ with the same second centered majorant moment at every fixed positive logarithmic width. Its CA deduction is verified. [Exact types and kernel audit](ca-contact-frequency/reports/unweighted-sieve-declarations.log)

`GuardMomentSieve` fixes $c,K$ before choosing any centre width, guard width or suppression tolerance. The premise supplies a weight family for those fixed parameters. Its exterior centered second moments use $c,K$ on both sides for every fixed exterior interval, with the majorant and eventual cutoff allowed to vary with that interval. The centre has the weighted first-moment limit $w$ and factorial second-moment upper bound $c^2w^2$. The guard remainder has weighted mean at most the chosen tolerance in the upper limit. The weights have dyadic mean tending to one and uniformly bounded dyadic second moment. The kernel-verified reduction chooses the guard and then the weights. Weighted Chebyshev and a geometric sum control both sides for every fixed observation radius, and Cauchy–Schwarz gives one lower proportion of integer starts independent of that radius. [Exact premises, envelope and kernel axioms](ca-contact-frequency/reports/guard-moment-declarations.log)

The divisor-sum estimates used to supply these premises are external mathematical deductions. The arithmetic audit identifies Propositions 4.2 and 5.1 and Lemma 5.4 of the preprint as inputs to the deduction. [Divisor-sum preprint cited in the arithmetic audit](https://github.com/openai/math/blob/main/preprints/Positive-lower-density-of-large-prime-gaps-September-25-2026/main.pdf)
