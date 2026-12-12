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

### Classical scales on the complete sequence

The exact scale premise is `CAThresholdScales a z γ`. In zero-based edge indexing, put $\ell_i^*=\log(i+2)$ and let $z_i$ be the coordinate of the level shared by $a_i,a_{i+1}$. It states the three limits

$$
\log z_i-\ell_i^*-\log\ell_i^*\to0,\qquad
\log\log a_i-\ell_i^*-\log\ell_i^*\to0,\qquad
\log\rho(a_i)-\log\ell_i^*\to\gamma.
$$

Here is the classical source-to-premise argument. The critical levels above any positive cutoff contain finitely many prime-exponent events, and every exponent present in a maximizer is supported by such an event. The strictly increasing complete tail therefore has $z_i\to\infty$. Any sufficiently large first-prime level that shares no higher-power event contains one simple fresh-prime edge. The first-prime levels affected by higher-power events are bounded by the number $E(x)$ of higher events through $x$. Every exceptional numerical edge is at a higher-event level, and the same level supplies at most $B$ edges by the optimizer multiplicity bound. For a prefix through $z_i$, this gives $i=\pi(z_i)+O_B(E(z_i)+1)$. The inequality includes prefixes ending within tied levels. The baseline higher-event estimate gives $E(x)=O(\sqrt{x}(\log x)^{3/2})$. The PNT gives $i\sim z_i/\log z_i$. Taking logs, then dividing by $\log z_i$, gives $\log(i+2)/\log z_i\to1$. Substituting its logarithm back gives the first scale limit.

At the shared parameter $\phi(z_i)$ all first primes below $z_i$ are mandatory, all above $z_i$ are absent, and the possible single first-prime boundary contributes at most $\log z_i$. Each higher exponent present adds $\log p\le\log z_i$ for an event counted by $E(z_i)$. Thus $\log a_i=\vartheta(z_i)+O((1+E(z_i))\log z_i)\sim z_i$, since the PNT gives $\vartheta(x)\sim x$ by partial summation. This proves the second scale limit. The CA Euler product is the Mertens product through $z_i$ times corrections $1-p^{-b_i(p)-1}$ for primes present, with at most one first-prime boundary factor omitted. For fixed $p$ the exponent $b_i(p)$ tends to infinity by the threshold rule. At primes present $p^{-b_i(p)-1}\le p^{-2}$, so dominated convergence applied to the logarithms gives a correction product tending to one. The omitted boundary factor tends to one as its prime grows. Mertens' third theorem now gives $\rho(a_i)\sim e^\gamma\log z_i$ and the third limit. Lean proves the deductions from these scale profiles. The three classical scale limits themselves enter the main declarations as theorem arguments. [Pinned threshold and higher-event development](https://github.com/LouisMlt/ca-contact-jumps/tree/7e68dcda685b774c8b26d635eadc74e3e00c1a47)

### Source-to-premise audit of the divisor-sum estimates

The relevant source is *Positive lower density of large prime gaps*, September 25, 2026 preprint, Proposition 4.2, Proposition 5.1 and Lemma 5.4. The following deductions use the estimates as stated in the preprint and the Fourier formula for the constants in the proof of Proposition 5.1. The source proofs of the analytic moment and cancellation estimates are external to Lean. The check here concerns their application to the exact formal premises. [Preprint](https://github.com/openai/math/blob/main/preprints/Positive-lower-density-of-large-prime-gaps-September-25-2026/main.pdf)

1. Write $L=\log X$ and average over integer $X<m\le2X$, with denominator $X$. For fixed $c_0>4$ choose $1/c_0<\sigma<1/4$. Choose a smooth compactly supported profile $F$ with $F(0)=1$, vanishing for $u\ge\sigma$, and $c=\int_0^\infty |F'(u)|^2\,du<c_0$. Smooth approximations to the linear profile give energy arbitrarily close to $1/\sigma$. For large $X$ and any fixed logarithmic shift range, $D_F(m;b)=1$ when $m+b$ is prime. The positive divisor other than one then has logarithmic coordinate $1+O(1/L)>\sigma$. Consequently $M_B=\sum_{b\in B}D_F(m;b)^2$ majorizes the ordinary prime count on the shift block $B$.

2. In Proposition 5.1, the unmarked budget is strictly below one and the one-distinct-prime-mark budget is strictly below $1/2$. For the unweighted window, the first moment of $M_B$ tends to $ct$ when $|B|/L\to t>0$. The off-diagonal second moment has two distinct double fibers and tends to $c^2t^2$. The diagonal has one fourfold fiber with finite constant $K$, and tends to $Kt$. Its constant is nonnegative by the nonnegative fourth power. Thus the centered second moment tends to $Kt$. These budgets use $4\sigma<1$. The same single profile fixes $c,K$ for all fixed widths. This supplies `FourthMomentSieve`.

3. For the weighted input choose $\tau>0$ with $2\tau+4\sigma<1$ and $2\tau<1/2$. Fix the centre width $w>0$, guard radius $H>w$, and suppression tolerance $\varepsilon>0$. The centre occupies shifts $(0,wL]$, and the guard remainder is $[-HL,0]\cup(wL,HL]$. Its normalized cardinality tends to $a=2H-w$. In Proposition 4.2 the cutoff construction uses $0<\beta<\gamma<\tau$ and the positive parameter of the block-size coefficients can be $a$. The proof uses the chosen $\tau$ through those strict inequalities. This allows the smaller simplex budget needed here. Choose one finite family with normalizing constant $A=\sum_j a^j\|f_j\|_2^2/j!>0$ and internal marked limit at most $A\varepsilon$. Take $W_X=Z^2/A$ and hold the family fixed while $X\to\infty$. The unmarked $Z^2$ and $Z^4$ moments yield normalization and bounded weight second moment using $2\tau<1$ and $4\tau<1$. The one-mark moment gives the centre mean $w$ and the guard mean upper bound $\varepsilon$. The guard mark uses deletion of the marked coordinate in the signed sum, with no extra multiplicity, as in equation (8). Uniformly for these shifts $\log(m+b)/L=1+O(1/L)$, so replacing the logarithmically weighted counts by ordinary counts preserves these limits. For the factorial second moment in the centre, majorize both distinct prime indicators by two squared divisor sums. Their shifts are outside the guard remainder. The budget $2\tau+4\sigma<1$ gives the normalized upper limit $c^2w^2$.

4. On either exterior block, the two guard factors and the two or four exterior factors have disjoint shift sets. In the absolutely convergent Fourier expression for the constant in Proposition 5.1, the transform factors by profile and each fiber factor $K_i$ depends only on the frequency coordinates of that shift fiber. Fubini therefore factors the guard and exterior constants, even for the fourfold exterior diagonal where formula (14) for fibers of size at most two does not apply. This yields the weighted exterior first moment $ct$ and second moment $c^2t^2+Kt$, with the same $K$ as in step 2. Thus $\mathbb E_X[W_X(M_B-ct)^2]\to Kt$ for either orientation. The near endpoint is open in the distance from the start, excluding the guard endpoints. For fixed $u\ge H$ and $v>u$, the block $(uL,vL]$ in the chosen orientation has $t=v-u$. This gives the individual exterior moment in `GuardWeights`.

5. Lemma 5.4 prints equal box lengths. Its proof applies directly to fixed unequal positive normalized lengths by choosing the modulus truncation using the shortest interval. With lengths $h_j\asymp L$, one has $Q\le\sqrt{\min_j h_j}$ and residue errors $O(Q/h_j)$. The proportion of colliding tuples is $O(1/L)$, and the Euler-product tail uses only the $O(L)$ diameter bound. This gives the product of the lengths for the shift sum. Split the guard union into its two components when applying the box estimate, and sum over those finitely many choices. Proposition 5.1 allows $O(L)$ shifts with any fixed diameter constant. A pattern with $t$ distinct unmarked shifts has $O(L^t)$ assignments, cancelling its leading normalization $L^{-t}$. A distinct summed prime mark adds $O(L)$ assignments and an outside $L^{-1}$. The normalized errors are $o(1)$ in both cases. The observation radius contributes only finitely many fixed shells at each application of the Lean envelope. There is no uniform-in-growing-radius use of the preprint.

The envelope proof audits the quantifier distinction directly. It yields one positive dyadic **proportion** of protected starts that works at every fixed exterior observation radius. The cutoff in $X$ is allowed to depend on that radius. The input moment estimates are averages over starts. The pointwise counts in the envelope hold on the selected set of starts. The subsequent CA counting proof gives a positive frequency on every sufficiently late CA prefix. [Guard declarations](ca-contact-frequency/reports/guard-moment-declarations.log) · [Frequency declarations](ca-contact-frequency/reports/jump-frequencies-declarations.log)
