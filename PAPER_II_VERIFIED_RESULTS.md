# Paper II results and proofs

This document summarizes the mathematical statements and proofs in manuscript v1.1. The accompanying declaration inventories specify the scope of the Lean projects. [Stochastic declarations](borel-renewal/reports/declarations-and-axioms.log) · [Arithmetic declarations](ca-contact-frequency/reports/declarations-and-axioms.log)

## The complete CA sequence

Fix an integer $k\ge 1$ and $0<\alpha<1$, and write $\delta=1-\alpha$. A classical CA state maximizes $\rho(n)n^{-\epsilon}$ for some $\epsilon>0$, where $\rho(n)=\sigma(n)/n$. Enumerate all classical CA states $a_i\ge 55440$ in increasing numerical order, including all tied maximizers. Use $x_i=(\log a_i)^\alpha$ and $y_i=\rho(a_i)^k$. Contacts maximize $y_i-\lambda x_i$ over the whole tail for some $\lambda\ge 0$. The reference state $a_1=55440$ participates in support comparisons and the denominator. Set its contact indicator to zero. Write $c_j$ for successive contact indices, $b_j=a_{c_j}$, and

$$
D_N=\frac1N\sum_{i\le N} I_i,
\qquad L_j=c_{j+1}-c_j,
\qquad W_j=\omega(b_{j+1}/b_j).
$$

Here $\omega$ counts distinct prime factors. A face with $L_j$ elementary transitions skips $L_j-1$ CA states. Collinear supporting vertices are retained as contacts. The all-ties baseline gives cofinal contacts, shows that each bounding contact is a unique classical maximizer at a noncritical parameter, and proves exact divisibility of successive contact values. [Paper I and the pinned baseline](https://github.com/LouisMlt/ca-contact-jumps/tree/7e68dcda685b774c8b26d635eadc74e3e00c1a47)

## Theorem 1. Supporting-margin conservation

For $i\ge 2$ let $\ell_i$ be the infimum of left secant slopes and $r_i$ the supremum of right secant slopes. Define $H_i=i(\log\ell_i-\log r_i)_+$ and $H_1=0$. Let $z_i$ be the critical coordinate of the elementary edge ending at $i$, and put $\widehat g_i=(z_{i+1}-z_i)/\log z_i$. Then

$$
\frac{1}{N}\sum_{i=2}^{N}H_i\longrightarrow\alpha,
\qquad 0\le H_i\le (1+o(1))I_i\widehat g_i.
$$

The threshold level of edge $i$ is $\phi(z_i)$ for $\phi(z)=\log(1+1/z)/\log z$. Equality of the classical objectives at its endpoints gives $\Delta\log\rho=\phi(z_i)\Delta\log a$ and $0<\Delta\log a\le\log z_i$. The classical tie bound controls the number of numerical edges at a double level. Higher-power events and tied levels contribute $O(\sqrt X(\log X)^{3/2})$ exceptional edges through coordinate $X$. The PNT gives $i\sim z_i/\log z_i$ and $\log a_i\sim z_i$. Mertens' product theorem and summable numerator corrections in the Euler product for $\rho$ give $\rho(a_i)\sim e^\gamma\log z_i$. Comparing normalized threshold gaps with increments of the logarithmic integral gives $N^{-1}\sum_{i=2}^N\widehat g_i\to 1$.

Cauchy's mean value theorem applied on each edge gives the full-sequence slope asymptotic $s_i\sim C i^{-\alpha}(\log i)^{k-1-\alpha}$ with $C=ke^{k\gamma}/\alpha$. For consecutive contacts $u<v$ with an interior vertex, the interior vertices lie strictly below the chord. Its slope $\mu$ satisfies $s_{u+1}<\mu<s_v$. Regular variation and eventual decrease of the leading profile force $v/u\to1$ along late faces. Each fitted slope $\mu_i$ is the width-weighted mean of the elementary slopes in its face and has the same asymptotic as $s_i$.

At a contact, the adjacent fitted slopes are the extremal secants. At a noncontact the positive margin and slope drop both vanish. At a collinear contact the fitted slopes coincide. Consequently $H_i=i(\log\mu_i-\log\mu_{i+1})$. Summation by parts gives

$$
\sum_{i=2}^N H_i = \sum_{i=2}^N \log\mu_i+\log\mu_2-N\log\mu_{N+1}.
$$

The contribution of $-\alpha\log i$ divided by $N$ tends to $\alpha$. The differences from the constant, log-log and $o(1)$ terms vanish. For domination, the adjacent edges already bound any local or global positive log margin by $i(\log s_i-\log s_{i+1})_+$. In the mean value formula the factor multiplying $\phi(z_i)$ increases, so the drop is at most $i\log(\phi(z_i)/\phi(z_{i+1}))$. Concavity of $\log$ makes $z\log(1+1/z)$ nondecreasing. It gives the explicit bound $\log(\phi(z)/\phi(w))\le (1+1/\log z)(w-z)/z$ for $1<z\le w$. Combining this with the threshold-index scale gives the eventual bound $(1+\varepsilon)\widehat g_i$ for every $\varepsilon>0$, uniformly over the local radius. At global noncontacts the factor $I_i$ follows from the vanishing margin. Lean checks the conservation and the radius-uniform domination from `CAThresholdScales` and the shared threshold coordinates of the complete sequence. [Conservation declarations](ca-contact-frequency/reports/conservation-declarations.log) · [Local transference declarations](ca-contact-frequency/reports/local-transference-declarations.log)

## Theorem 2. Arithmetic density bounds and large jumps

The paper proves, with the classical and published sieve inputs listed in the [premise inventory](PAPER_II_ANALYTIC_PREMISES.md),

$$
(1-\sqrt{3.454\,\delta})_+^2\le\liminf_N D_N\le\limsup_N D_N\le1-c_{k,\alpha},
\qquad c_{k,\alpha}>0.
$$

For every fixed integer $M\ge 2$ it also gives

$$
\liminf_{N\to\infty}\frac1N\sum_{\substack{c_{j+1}\le N\\ W_j\ge M}}L_j>0.
$$

This last frequency is weighted by transitions in completed faces. The separate contact-rooted result below requires its restricted parameter range and further premises.

**Lower bound.** For fixed $t>0$ count primes in $(n,n+\lfloor t\log X\rfloor]$ over uniform integer starts $1\le n\le X$. The first moment tends to $t$. The pair estimate and the ordered-pair count give an upper second moment of $t+Bt^2+o(1)$ with $B=3.454$ in the limit. The parity-inclusive singular series has mean two on even offsets and mean one over all positive shifts. Cauchy–Schwarz gives a lower proportion $t/(1+Bt)$ of nonempty windows. At $X=\lceil z_{N+1}\rceil$, an integer start in $[z_i,z_{i+1})$ can be nonempty only if its right end reaches $z_{i+1}$. There are at most $1+\min(z_{i+1}-z_i,\lfloor t\log X\rfloor)$ such starts per threshold interval. Summing and using the threshold-index scale gives a lower mean $t/(1+Bt)$ of $\min(\widehat g_i,t)$ on CA prefixes. Subtracting from the unit gap mean gives the upper excess-gap mean $1-t/(1+Bt)$. Conservation and $I_i\widehat g_i\le t I_i+(\widehat g_i-t)_+$ imply $\liminf D_N\ge 1/(1+Bt)-\delta/t$. Optimizing over positive $t$ gives the displayed bound. Lean checks the singular-series normalization and the entire implication from the weighted pair estimate, PNT, and the classical sequence and scale data. [Exact quantitative-density declarations](ca-contact-frequency/reports/quantitative-density-declarations.log)

**Upper bound and large jumps.** Fix $M\ge2$ and use Mastrostefano at a sufficiently small fixed positive width $\lambda<\delta/4$. The number of spoiled integer starts from higher transitions and ties is $o(X)$. The surviving windows give $\gg X/\log X$ distinct clean prime blocks because at most $O(\log X)$ starts can name a single first prime. On a clean edge the limiting log-slope increment at normalized gaps $g$ is $\delta-g$. For these blocks the increments are strictly positive. Each internal vertex lies below the chord through its two neighbors and is excluded from global contact. Taking $M=2$ gives the strict upper density bound. For general $M$, all $M$ fresh primes of a block enter within a single face and divide its quotient. Mark its first edge. Counting distinct marked edges weights each qualifying face by at most its length. The face crossing the prefix cutoff costs $o(N)$ by Theorem 1's locality estimate, giving the completed-face inequality. Lean checks both results using the explicit Mastrostefano input and the complete CA scales. The checked proof uses the finite narrow-gap slope estimate already in the project, and its face locality bound holds at every fixed relative tolerance. [Cluster declarations](ca-contact-frequency/reports/cluster-statistics-declarations.log)

**Face discrepancy.** Let $E_j$ count the edges in face $j$ that are outside simple first-prime transitions. To bound $W_j$ from above, mark each prime in the exact quotient at the first state where its exponent exceeds the exponent at the left endpoint. If two primes first exceed their starting exponents at the same state, the exponent boundary rule lets us remove one of them while retaining a maximizer at the same parameter. The resulting integer is earlier and still has the increased exponent at the other prime. If it lay at or before the left endpoint, uniqueness at that contact would make it divide the left endpoint, contradicting the increased exponent. This contradicts the choice of the marked state, so $W_j\le L_j$. Each of the $L_j-E_j$ simple first-prime edges supplies a distinct fresh prime, and divisibility at the bounding contacts places all of them in the exact quotient. Therefore

$$
0\le L_j-W_j\le E_j,
\qquad 0\le\sum_{j\le J}(L_j-W_j)=o(c_{J+1}).
$$

Lean checks both inequalities and their cumulative form for the complete numerical sequence. [Face discrepancy declarations](ca-contact-frequency/reports/face-discrepancy-declarations.log)

## Theorem 3. The global stochastic Borel law

Let $E_i$ be independent unit exponentials on the bilateral lattice. Set $S_{i+1}-S_i=\delta-E_i$ and $Y_i-Y_{i-1}=S_i$. Contacts belong to the global upper concave majorant of $(i,Y_i)$. For $0\le\delta<1$, conditional on a contact at zero, the entire sequence of consecutive lengths on both sides has product law with masses

$$
p_m(\delta)=e^{-m\delta}\frac{(m\delta)^{m-1}}{m!},\quad m\ge1,
\qquad p_1(0)=1,\quad p_m(0)=0\ \ (m>1).
$$

The contact intensity is $1-\delta$, the Palm mean length is $1/(1-\delta)$ and the per-contact zero-skip frequency is $e^{-\delta}$. The manuscript also proves stationarity, ergodicity and a product law for the unit exponential corner margins, independent of all the lengths. [Stochastic Lean audit](borel-renewal/AUDIT.md)

**Volume and the unmarked proof.** For a face of length $m$, closing the internal gap vector to the simplex of total $m\delta$ gives a cyclic integrated bridge. Except on null hyperplanes, exactly one rotation puts every interior partial sum below the chord, by starting at the unique cyclic maximum. Rotation preserves simplex volume. The volume is $m^{m-2}\delta^{m-1}/(m-1)!$ for $m\ge 2$, and one for a singleton. Finite-hull probability factorization retains the separate first, last, interior and singleton weights. For prescribed consecutive faces with matched exterior padding, the cut exponentials telescope against the internal exponential density. The word probability is the common exterior factor times the product of the Borel masses. Shrinking finite contact events to the global events sends the exterior factor to the contact probability. The resulting cylinder laws identify the full bilateral Palm product, with independent half-sequences. The contact intensity follows from the reciprocal-mean identity by assigning each lattice site to its preceding contact.

**Marks in v1.1.** With exterior gaps and face interiors fixed, the cut gaps are translated by their support thresholds to the nonnegative margins at the cuts. The Jacobian is one. In the summed exponential density the internal endpoint corrections cancel. Integrating over margin thresholds $t_j\ge 0$ multiplies the unmarked word probability by $\prod_j e^{-t_j}$. Stationarity and Palm normalization extend this to finite coordinates on both sides. The $\delta=0$ case has strictly decreasing slopes almost surely and a contact at every site.

## Theorem 4. Conditional arithmetic Borel laws

Assume PG from the [premise inventory](PAPER_II_ANALYTIC_PREMISES.md). For every fixed $k,\alpha$ in the stated range, $D_N\to\alpha$. For every fixed length $r\ge 1$ and positive integer word $(m_1,\ldots,m_r)$, the empirical frequency at contact roots of

$$
(L_j,\ldots,L_{j+r-1})=(m_1,\ldots,m_r)
$$

tends to $\prod_{h=1}^r p_{m_h}(1-\alpha)$. The same product holds for the $W$ word, and the coupled unmarked limit is concentrated on equal words. Both the frequency of $L_j=1$ and the frequency of $L_j=1$ with $b_{j+1}/b_j$ prime tend to $e^{\alpha-1}$. The empirical means of $L_j$ and $W_j$ each tend to $1/\alpha$.

The manuscript additionally proves that the site-rooted empirical law of $H_i$ tends weakly to $(1-\alpha)\delta_0+\alpha\operatorname{Exp}(1)$. At contact roots it proves that $r$ consecutive lengths and their $r+1$ endpoint margins have limiting law $p_\bullet(\delta)^{\otimes r}\otimes\operatorname{Exp}(1)^{\otimes(r+1)}$, also with $W$ in place of $L$. These statements describe empirical limits of the arithmetic sequence. The continuous marked laws are mathematical results in the manuscript. The Lean arithmetic declarations establish the unmarked laws and the fixed-radius signed-margin statistics. [Unmarked declaration types](ca-contact-frequency/reports/fixed-window-pg-declarations.log)

**Fixed-radius approximation.** For adjacent clean prime edges at $p<q$ and $q-p\le K\log p$, with $K$ fixed, the exact clean-edge factorization gives

$$
\frac p{\log p}\log(s_q/s_p)=\delta-\frac{q-p}{\log p}+o(1)
$$

uniformly. The width ratios tend uniformly to one on a fixed bounded-gap block. For a secant, first take the width-weighted mean of the slopes. After dividing by a common base slope, linearize that mean and its logarithm at one. This yields the model secant average of the integrated slope increments. Fixed-radius prime and CA windows align outside $o(N)$ roots. PG and bounded-gap truncation give joint convergence of signed local margins. The model signed margin is an independent central exponential minus a nonnegative exterior-dependent shift and has no atoms. Positive local margins are dominated by $(1+o(1))\widehat g_i$, whose empirical means tend to the exponential mean one. This supplies uniform integrability.

**Saturation.** At radius $R$, let $Z_{i,R}$, $H_{i,R}=(Z_{i,R})_+$ and $J_{i,R}$ denote the signed margin, positive margin and local contact flag. Both local quantities dominate the global counterparts. Model memorylessness gives a positive-margin mean $d_R$ equal to the local contact probability, with $d_R\downarrow\alpha$. For $\eta>0$,

$$
0\le J_{i,R}-I_i\le \mathbf{1}_{0\le Z_{i,R}\le\eta}+\frac{H_{i,R}-H_i}{\eta}.
$$

The mean margin loss tends to $d_R-\alpha$ by conservation. The near-zero band contributes at most $\eta$ in the fixed-radius limit. At fixed $\eta$ send $N\to\infty$ and then $R\to\infty$, and finally send $\eta\downarrow0$. This gives the global flag laws and density from the local ones. For the manuscript's marked extension the same vanishing mean loss bounds the error of bounded Lipschitz tests on finite vectors of local and global margins. The limiting global flags and margins have the model law.

**Contact rooting and moments.** A fixed word of completed faces is a finite binary contact pattern beginning and ending at contacts. Its site-rooted frequency is $\alpha$ times the Palm word probability. Cut at the $J$th contact and divide by the contact density to get the contact-rooted law. By the face discrepancy and positive limiting density, only $o(J)$ of the first $J$ faces have $L_j\ne W_j$. For any fixed word this affects only $o(J)$ roots. Exceptional edges likewise affect only $o(J)$ singleton prime quotients. The sum of the lengths is $c_{J+1}-c_1$, which divided by $J$ tends to $1/\alpha$. The discrepancy bound gives the same mean for the $W_j$. This argument establishes first moments directly.

## Separate positive-frequency theorem for $3/4<\alpha<1$

The declaration `CAFrequency.ca_jump_frequencies_above_three_quarters_of_guardMomentSieve` takes any complete increasing CA tail $a$ beginning at $55440$, its genuine contact enumeration $c$, shared threshold coordinates $z$, and the three limits in `CAThresholdScales` for some $\gamma$. The analytic premises are `PrimeCountingAsymptotic`, `ClassicalCAMaxMultiplicityBound B` for some natural number $B$, `MastrostefanoInput`, `FourthMomentSieve` and `GuardMomentSieve`. For every integer $k\ge1$ and $3/4<\alpha<1$, it gives on that same sequence

$$
\liminf_N D_N>0,
\qquad\liminf_J \frac{\#\{j<J: L_j=1,\ b_{j+1}/b_j\text{ prime}\}}{J}>0,
\qquad\forall M\in\mathbb N,\quad\liminf_J\frac{\#\{j<J: W_j\ge M\}}{J}>0.
$$

Here Lean uses zero-based samples $i<N$ and $j<J$. Each positive lower frequency is stated as the existence of a constant $d>0$ with count at least $d$ times the prefix length for all sufficiently large prefixes. In the last clause that constant and its cutoff may depend on $M$. The reference state is included in the site prefix and fails the contact predicate. Contact gaps are sampled at contact roots. The proofs use the actual quotient and the complete numerical tail. [Exact theorem and premises](ca-contact-frequency/reports/jump-frequencies-declarations.log)

The all-ties log-width bound follows by removing a prime whose exponent increased at an adjacent classical event. The resulting integer maximizes at the same parameter and must lie at or before the left state. For a late reversal the exact slope formula bounds the critical-level drop by the ordinate gain and the logarithmic abscissa gain. The width bound then gives the sharp coefficient $1-\alpha$ up to an arbitrarily small error, uniformly over the later endpoint. [Reversal declarations](ca-contact-frequency/reports/reversal-declarations.log)

For the singleton clause, the weighted moments give a fixed positive proportion of dyadic starts with a unique prime in the central interval, an empty guard remainder, and sufficiently few primes in every exterior interval up to any fixed observation radius. The weight and its positive lower proportion are fixed before the observation radius. Delete the vanishing fraction of starts whose fixed observation windows meet higher critical events. If the slope at the selected prime reverses with a nearby CA slope, the sharp coordinate bound forces too many exterior primes on the side of that reversal. This proves local slope ordering. Counting the starts per selected prime and taking the integer cutoff below the terminal CA threshold give the same positive lower CA-index proportion at every fixed local radius. Unweighted gap deficits control the proportion of distant obstructions. Choose a fixed local radius with fewer distant obstructions than locally ordered prime edges. Each surviving edge has global support at both endpoints, giving a distinct singleton contact face with prime quotient. [Guard moments](ca-contact-frequency/reports/guard-moment-declarations.log) · [CA transfer](ca-contact-frequency/reports/jump-frequencies-declarations.log)

The theorem `ca_density_and_large_jumps_above_three_quarters_of_fourthMomentSieve` proves the density and large-jump clauses from the unweighted fourth moments alone, with the named classical and Mastrostefano inputs. Each crowded prime anchor supplies a fixed logarithmic number of starts for the upper tail of the prime-count majorant. Iterating the dyadic bound transfers it to arbitrary prime cutoffs, and cleaning a fixed number of transitions transfers it to arbitrary complete CA prefixes. The sharp reversal estimate and the resulting gap deficits bound the total lengths of long faces. This leaves enough rising blocks in bounded-length faces to give a positive contact-rooted frequency at every prescribed jump threshold. [Exact declarations](ca-contact-frequency/reports/unweighted-sieve-declarations.log)
