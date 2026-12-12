# Genuine CA contact and prime-factor jump frequencies

This Lean 4 project verifies the deterministic and arithmetic deductions behind the CA contact frequency programme. It uses genuine global supporting contacts on the all-ties CA tail. [Verification status](SUMMARY.md)

The primary declarations are `ca_density_and_large_jumps_of_prime_window_inputs` and `ca_one_prime_zero_skip_of_threshold_inputs`. The former gives positive lower contact density and positive lower frequency above every fixed distinct-prime-factor threshold. The latter gives positive lower frequency of adjacent classical CA states that are both contacts and whose quotient is prime. Both accept explicit analytic premises and hold for any \(0<\alpha<1\) at which those premises can be supplied. [Lean sources](CAFrequency.lean) · [Audit](AUDIT.md) · [Research notes](RESEARCH.md)

## Reproduce

The toolchain file pins Lean 4.35.0. The Lake manifest pins Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and the public all-ties project `7e68dcda685b774c8b26d635eadc74e3e00c1a47`. With `elan`, Git, Python 3 and `rg` available, run from this directory.

```sh
elan toolchain install leanprover/lean4:v4.35.0
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
python3 scripts/reduce_baseline_imports.py
export MATHLIB_CACHE_DIR="$PWD/.lake/mathlib-cache"
lake exe cache get \
  Mathlib.Analysis.SpecialFunctions.ImproperIntegrals \
  Mathlib.NumberTheory.EulerProduct.Basic Mathlib.NumberTheory.Chebyshev \
  Mathlib.NumberTheory.ArithmeticFunction.Misc Mathlib.NumberTheory.ArithmeticFunction.Moebius \
  Mathlib.NumberTheory.Harmonic.Bounds Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics \
  Mathlib.Analysis.SpecialFunctions.Pow.Integral Mathlib.Tactic.Linarith \
  Mathlib.Tactic.NormNum.Prime Mathlib.Tactic.GCongr Mathlib.Tactic.Positivity \
  Mathlib.Tactic.FieldSimp Mathlib.Tactic.Ring Mathlib.Data.Nat.Nth \
  Mathlib.Algebra.Order.Floor.Ring Mathlib.Topology.Order.IntermediateValue \
  Mathlib.Analysis.Calculus.Deriv.MeanValue \
  Mathlib.Analysis.Normed.Group.Tannery Mathlib.Analysis.SpecialFunctions.Log.Summable
bash scripts/check_submission.sh
bash scripts/replay_kernels.sh
```

The import overlay is optional with a full Mathlib cache. It narrows two `import Mathlib` lines in the pinned dependency checkout and checks the commit before editing. The project rebuilds the baseline proof texts with those imports. Lake reports the resulting local changes in that checkout. The checked source uses the older module format where it imports legacy CA modules, which accounts for the mixed module-format warnings. [Import overlay](scripts/reduce_baseline_imports.py)

The declaration report records exact types and `#print axioms` output. The stated premises are ordinary theorem parameters. [Build log](reports/build.log) · [Kernel replay](reports/kernel-replay.log) · [Declarations and axioms](reports/declarations-and-axioms.log) · [External inputs](EXTERNAL_INPUTS.md) · [Stochastic project](../borel-renewal/README.md)

## Supporting-margin conservation

`CAFrequency.ca_supporting_margin_conservation_of_threshold_scales` proves that the empirical mean of the supporting margins on the complete CA tail tends to $\alpha$ from the three classical scale asymptotics in `CAThresholdScales`. The proof derives the elementary slope profile, then uses global supporting chords, the width-weighted slope formula and summation by parts. The geometric enumeration includes the reference vertex with margin zero.

`CAFrequency.contact_density_of_conservation_saturation` gives the deterministic passage from fixed-radius means, contact frequencies and small-margin bounds to the global contact density. [Types and kernel axioms](reports/conservation-declarations.log)

```sh
lake build
lake env lean audit/Conservation.lean
lake env leanchecker -v CAFrequency.CAThresholdScales
lake env leanchecker -v CAFrequency.ContactSaturation
```

## Fixed-window comparison

`tendsto_clean_pair_log_slope_expansion` gives the rescaled slope change $1-\alpha-(q-p)/\log p$ with vanishing error for clean prime pairs with bounded normalized gaps and the classical log-size scale. `log_weighted_exp_mean_eq_derivative` treats secants with their actual positive widths. The local secant lemmas relate the restricted margins to global supporting lines, and `ca_threshold_gap_empirical_mean_of_threshold_scales` gives mean one for the full threshold-gap sequence. `PrimeGapProductHypothesis` states weak convergence of each fixed block of consecutive normalized prime gaps. [Types and kernel axioms](reports/window-comparison-declarations.log)

```sh
lake build
lake env lean audit/WindowComparison.lean
```

`primeGap_modelMargins_of_PG` gives the joint law of integrated-walk margins evaluated on actual prime-gap blocks. `empiricalProbability_tendsto_of_prefixMatching` shows that weak limits transfer under injective comparisons on all but a vanishing fraction of both prefixes. [Cross-project types and kernel axioms](reports/fixed-window-pg-declarations.log)

```sh
(cd ../borel-renewal && lake build)
LEAN_PATH="$(realpath ../borel-renewal/.lake/build/lib/lean)${LEAN_PATH:+:$LEAN_PATH}" \
  lake env lean audit/FixedWindowPG.lean
```

`ca_contact_density_of_PG` proves the arithmetic density limit $\alpha$ on the complete CA tail, omitting the reference observation. Its premises are PG, the prime rank form of the PNT, the classical optimizer multiplicity bound, and the full-sequence threshold scales, along with the genuine CA and contact enumerations. It derives the local signed margin laws, band estimates and positive-margin means from those premises. [Exact type and axioms](reports/fixed-window-pg-declarations.log)

With the same premises, `ca_joint_contact_spacing_of_PG` proves the empirical Borel product law for every fixed vector of consecutive contact spacings. Its argument `n j` counts skipped states, so the sampled spacing is `n j + 1`. The site law for a word of contact flags is converted to contact-rooted sampling by evaluating whole prefixes at contact cutoffs and dividing by the contact density. [Exact types and axioms](reports/fixed-window-pg-declarations.log)

`ca_face_discrepancy` bounds $L_j-W_j$ between zero and the number of nonsimple edges inside the face. The bound also controls its sum over completed faces. Under PG the resulting limits are the joint Borel law for the distinct prime-factor jump sizes, the coupled law of spacing and jump words, the zero-skip frequency $e^{\alpha-1}$ with or without the prime-quotient requirement, and the two empirical first moments $1/\alpha$. [Face discrepancy](reports/face-discrepancy-declarations.log) · [Conditional limit declarations](reports/fixed-window-pg-declarations.log) · [Verification log](reports/pg-density-verification.log)

`tendsto_localSignedSupportingMargin_of_log_edges` passes from a fixed array of rescaled log slopes and width ratios to the actual local signed margin. It applies the log mean-value formula to each chord, then takes the finite left minimum and right maximum. `ca_positive_local_margin_eventually_dominated` bounds its positive part by $(1+\varepsilon)$ times the normalized threshold gap, simultaneously for every radius and including ties. The empirical frequency and mean lemmas use null frontiers and truncation with an integrable dominating law. [Types and kernel axioms](reports/local-transference-declarations.log) · [Build and kernel replay](reports/local-transference-verification.log)

```sh
lake build
lake env lean audit/LocalTransference.lean
for target in WeightedSecantLimit CAWindowDomination FiniteMarginStatistics; do
  lake env leanchecker -v "CAFrequency.$target"
done
```

`ca_clean_window_margin_uniform` proves the clean-window comparison uniformly on bounded gap vectors. `exceptionalCAEdges_density_zero` counts the complement of simple first-prime edges in the complete CA sequence under a classical optimizer multiplicity bound. Consecutive clean edges carry consecutive primes. `ca_thresholdGapBlock_weak_of_PG` uses that alignment, the threshold scale and the prime rank form of the PNT to transfer PG to whole prefixes of CA threshold-gap blocks. [Types and kernel axioms](reports/ca-window-alignment-declarations.log) · [Verification log](reports/ca-window-alignment-verification.log)

```sh
lake build
lake env lean audit/CAWindowAlignment.lean
for target in CAPrimeAlignment PrefixCutoff CAThresholdGapLaw CACleanWindowGeometry; do
  lake env leanchecker -v "CAFrequency.$target"
done
```

## Quantitative lower contact density

`ca_contact_density_lower_of_weighted_prime_pairs` derives the lower bound $(1-\sqrt{B(1-\alpha)})_+^2$ from the weighted prime-pair sieve with a parity-inclusive mean-one series. The proof counts ordered pairs in integer-start windows, applies the first two moments, and converts nonempty windows into a truncated-gap bound on complete CA prefixes. The theorem lists the PNT, classical scale data and pair sieve as explicit inputs. `ca_contact_density_lower_3454_of_fouvry_grupp` uses the textbook singular series and proves its mean-one normalization, leaving the published sieve estimate as an explicit premise. [Types and kernel axioms](reports/quantitative-density-declarations.log) · [Verification log](reports/quantitative-density-verification.log)

```sh
lake build
lake env lean audit/QuantitativeDensity.lean
for target in CAQuantitativeDensity CAWindowTruncation PrimeWindowMoments PrimeWindowAsymptotics PrimePairSieve PrimePairSingularSeries; do
  lake env leanchecker -v "CAFrequency.$target"
done
```

## Short prime clusters and completed faces

The Mastrostefano transfer maps clean integer starts to actual consecutive edges of the complete CA tail and controls their multiplicity on every late prefix. `ca_contact_density_upper_strict` gives a strict upper contact density bound for every $0<\alpha<1$. `ca_transition_weighted_large_jumps` gives positive lower mass of completed faces with at least any fixed number of distinct prime factors in the jump. The mass is weighted by face lengths. Both results use the classical CA scales and the named prime-window input. [Types and kernel axioms](reports/cluster-statistics-declarations.log) · [Verification log](reports/cluster-statistics-verification.log)

```sh
lake build
lake env lean audit/ClusterStatistics.lean
lake env leanchecker -v CAFrequency.CAClusterTransfer
lake env leanchecker -v CAFrequency.CAClusterStatistics
```

## Positive contact-rooted frequencies above three quarters

`ca_jump_frequencies_above_three_quarters_of_guardMomentSieve` gives positive lower contact density, positive lower frequency of singleton faces with prime quotient, and positive lower frequency of jumps above every fixed prime-factor threshold. The threshold, cluster, unweighted sieve and guarded weighted sieve reductions are in the arithmetic library. [Exact types and kernel axioms](reports/jump-frequencies-declarations.log) · [Verification log](reports/jump-frequencies-verification.log) · [Analytic source audit](../PAPER_II_ANALYTIC_PREMISES.md)
