# Contact Density and Conditional Jump Statistics in Fixed-Level Colossally Abundant Contact Sets

[![Lean build and kernel replay](https://github.com/LouisMlt/ca-contact-jumps-stat/actions/workflows/verify-lean.yml/badge.svg?branch=main)](https://github.com/LouisMlt/ca-contact-jumps-stat/actions/workflows/verify-lean.yml)

Lean 4 companion for Paper II. It includes the stochastic Borel renewal theorem, the unmarked arithmetic Borel laws under PG, and quantitative contact-density and jump-frequency results from explicit sieve inputs. Global continuous margin marks and their joint laws with face lengths remain informal. The arithmetic code retains the complete CA sequence with all maximizing ties. [Paper I article](https://ai.vixra.org/abs/2611.0057) · [Paper I Lean repository](https://github.com/LouisMlt/ca-contact-jumps)

## Code and verification

| Lake project | Formal results | Verification |
|---|---|---|
| [`borel-renewal/`](borel-renewal/) | Finite-hull volume and exact partition probabilities, bilateral Palm Borel product law and independent halves, intensity, lattice density, and zero-skip frequency | [Earlier build log](borel-renewal/reports/build.log) · [Exact types and axioms](borel-renewal/reports/declarations-and-axioms.log) · [Rebuild instructions](borel-renewal/README.md) |
| [`ca-contact-frequency/`](ca-contact-frequency/) | Genuine contact enumeration and hull geometry, positive lower contact density and large-jump frequencies from prime-window inputs, and prime-quotient zero-skip frequency from threshold and guard inputs | [Earlier build log](ca-contact-frequency/reports/build.log) · [Earlier kernel replay log](ca-contact-frequency/reports/kernel-replay.log) · [Exact types and axioms](ca-contact-frequency/reports/declarations-and-axioms.log) · [Rebuild instructions](ca-contact-frequency/README.md) |

Both projects pin Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The arithmetic project uses Paper I at `f686e7ce9662938e0bea159305dc77d6c7c4ca2d`. The links above give the exact declaration types and their mathematical premises.

## Paper II results

- [Lean verification status](PAPER_II_LEAN_STATUS.md)
- [Mathematical results and proof summaries](PAPER_II_VERIFIED_RESULTS.md)
- [Analytic premises and references](PAPER_II_ANALYTIC_PREMISES.md)
- [Conditional arithmetic Borel law under PG](ca-contact-frequency/reports/fixed-window-pg-declarations.log)
- [Quantitative lower density from the weighted prime-pair sieve](ca-contact-frequency/reports/quantitative-density-declarations.log)

## Reproduce the CI verification

Run these commands from the repository root in a fresh checkout with Bash, Python 3, Git, ripgrep, elan and network access. The dependency script reads the committed Lake manifests and shares one pinned Mathlib checkout and cache across the two nested projects. The root Comparator manifest pins the same dependencies.

```sh
elan toolchain install "$(cat borel-renewal/lean-toolchain)"
python3 scripts/verification_dependencies.py --fetch
(cd borel-renewal && lake exe cache get)
bash scripts/verify.sh
```

The root verification script builds both nested projects and checks the exact, unmodified Paper I dependency and both Mathlib pins before and after the build. It compares regenerated theorem statements, printed premises and axiom dependencies with the committed reports. It replays every local proof module and the cross-project arithmetic Borel module with the pinned Lean kernel. The root Comparator candidate is built separately with `lake build`; the `palomar-paper2.yml` workflow runs the authoritative sandboxed preflight. CI runs on pushes and supports manual dispatch. It publishes the fresh logs, commit, pins and source hashes as the `lean-verification-<commit>` artifact on the run page. Local verification writes fresh logs to `reports/ci/`. The logs linked in the project table record earlier checks. [GitHub Actions runs](https://github.com/LouisMlt/ca-contact-jumps-stat/actions)

To cite the formalization, use the repository title and the commit you verified.

## Palomar full-entry scope

The root `PaperIIChallenge.lean`, `PaperIISolution.lean` and `comparator.json` form one full Paper II Comparator entry covering the 72 declarations listed below. The Challenge restates the required definitions using only Mathlib and marks the 72 theorem placeholders with `sorry`; the Solution imports the real proof modules and incorporates the existing cross-project PG proof body. `definition_names` is empty, and the only permitted axioms are `propext`, `Quot.sound` and `Classical.choice`.

Explicit `Nat.rec` definitions, direct library proof terms, and five auxiliary-cache resets keep elaboration independent of the Challenge module name without changing the 72 principal signatures. The cache commands reset only Lean’s local auxiliary-lemma cache at original module boundaries; they do not hide definitions or proofs.

**Scope boundary.** PG itself is not proved. Global continuous margin marks and their joint laws with face lengths are not formalized and are not selected. No standalone ergodicity declaration is selected. Finite marked-window identities and fixed-radius margin results are included only for the explicit declarations below. Supporting lemmas remain in the Solution without being separately advertised as principal results. Full-range positive contact-rooted frequency is also outside scope; the positive-frequency theorem here is restricted to 3/4 < α < 1 and uses explicit sieve inputs.

**Bibliographic source.** [Paper II, Hexagon v1](https://hexagonmath.org/2612.07311v1), CC-BY-4.0. Hexagon v1 is the authoritative manuscript and latest available version. The supplied TeX’s `v1_3` comment and internal `v1.1`/`v1.4` labels are non-authoritative development labels.

The exact formal statement and every hypothesis are in `PaperIIChallenge.lean`; the accounts below are a reading guide, not a substitute for the formal signatures.

### Finite stochastic milestones

No external mathematical hypothesis; these statements use the explicit finite exponential model and Mathlib measure machinery.

| Declaration | Plain-language account |
|---|---|
| `BorelRenewal.volume_residualPolytope_cayley` | For m ≥ 2, the residual polytope volume is m^(m-2)δ^(m-1)/(m-1)!. |
| `BorelRenewal.finite_partition_probability` | Factors a finite partition probability into its exterior exponential factor and positional block weights. |
| `BorelRenewal.finite_hull_probability` | Computes the exact probability that an ordered finite exponential sample realizes the specified finite-hull partition. |
| `BorelRenewal.marked_probability` | A finite marked word has probability exp(-(δ+a+b)) times the product of its Borel masses. |
| `BorelRenewal.windowWord_probability` | A padded finite-window word has probability windowBase δ Q times the product of its Borel masses. |

### Global unmarked renewal laws

No external mathematical hypothesis; the bilateral exponential model and all δ bounds are explicit in the declarations. These are unmarked laws, not the manuscript’s full global continuous marked law.

| Declaration | Plain-language account |
|---|---|
| `BorelRenewal.global_word_probability` | A global hull word has probability equal to the contact probability times the product of its Borel masses. |
| `BorelRenewal.global_facePattern_probability` | For 0 < δ < 1, a global face pattern has probability (1-δ) times the product of its Borel masses. |
| `BorelRenewal.borel_palm_renewal` | Finite face-word probabilities under Palm conditioning factor as products of the explicit Borel masses. |
| `BorelRenewal.palm_borel_product` | The Palm law of the full skipped-count sequence is the infinite product of the Borel skipped-count distribution. |
| `BorelRenewal.palm_borel_iid` | The skipped-count coordinates are independent and identically distributed under Palm conditioning. |
| `BorelRenewal.palm_borel_halves_independent` | The left and right half-sequences of skipped counts are independent under Palm conditioning. |
| `BorelRenewal.palm_borel_faceLength_product` | Under Palm conditioning, the entire bilateral sequence of positive face lengths has the infinite-product Borel length law. |
| `BorelRenewal.borelLengthDistribution_singleton` | The positive length m has Borel mass exp(-δm)(δm)^(m-1)/m!, including the degenerate conventions at δ=0. |
| `BorelRenewal.borelMass_normalized` | For 0 ≤ δ < 1, the displayed Borel masses sum to one. |
| `BorelRenewal.borelMass_mean` | For 0 < δ < 1, the Borel length mean is 1/(1-δ). |
| `BorelRenewal.palmMeasure_ae_consecutive` | Under Palm conditioning, contactAt almost surely enumerates consecutive contacts in both directions. |

### Stochastic hull geometry

No external mathematical hypothesis; coercivity, no-collinearity and δ hypotheses appear explicitly where required.

| Declaration | Plain-language account |
|---|---|
| `BorelRenewal.bilateral_integrated` | The constructed bilateral slope and height sequences satisfy the integrated-walk recurrence with zero initial slope and height. |
| `BorelRenewal.bilateralPath_ae_coercive` | For δ < 1, the bilateral path is almost surely coercive after every affine tilt, so the global hull and contacts are well defined. |
| `BorelRenewal.bilateralPath_ae_noCollinear` | Almost surely, no three strictly ordered vertices of the bilateral path have equal adjacent secant slopes. |
| `BorelRenewal.contacts_unbounded` | For a coercive path with no collinear triples, every integer has a supporting contact at or before it and another strictly after it. |
| `BorelRenewal.globalHull_face_eq` | On every next-contact face, the global least concave majorant agrees with that face’s chord. |
| `BorelRenewal.globalHull_face_slope_drop` | Under the no-collinear-triples hypothesis, consecutive global-face chord slopes strictly decrease. |

### Stationarity, intensity and frequencies

No external mathematical hypothesis; the explicit bilateral model and δ bounds are the only premises.

| Declaration | Plain-language account |
|---|---|
| `BorelRenewal.contactField_stationary` | The Boolean contact field is stationary under shifts of the bilateral lattice. |
| `BorelRenewal.contactIntensity_eq` | For 0 < δ < 1, the contact probability at the origin is 1-δ. |
| `BorelRenewal.contact_probability_eq` | For 0 < δ < 1, every integer vertex has contact probability 1-δ. |
| `BorelRenewal.zero_skip_palm_probability` | Under Palm conditioning, the probability of a zero-skip face is exp(-δ). |
| `BorelRenewal.palm_contact_growth` | For 0 < δ < 1, proves the almost-sure asymptotic growth of contact locations under Palm conditioning. |
| `BorelRenewal.palm_skip_strongLaw` | Proves the strong law for the skipped-count sequence under Palm conditioning. |
| `BorelRenewal.palm_skip_frequency` | The almost-sure empirical frequency of each skipped count under Palm conditioning equals its Borel mass. |
| `BorelRenewal.palm_zero_skip_frequency` | The Palm per-face frequency of zero-skip faces is exp(-δ). |
| `BorelRenewal.ae_zero_skip_frequency_at_contacts` | For 0 ≤ δ < 1 and every injective face selector, the almost-sure per-contact zero-skip frequency is exp(-δ). |
| `BorelRenewal.ae_lattice_contact_density` | For 0 < δ < 1, the almost-sure lattice contact density in increasing integer windows is 1-δ. |
| `BorelRenewal.ae_lattice_contact_density_at_contacts` | Proves the contact-rooted form of the almost-sure lattice contact density theorem for 0 < δ < 1. |

### Fixed-radius stochastic margins

No external mathematical hypothesis; these fixed-radius results do not assert the informal global continuous marked product law.

| Declaration | Plain-language account |
|---|---|
| `BorelRenewal.localPatternEvent_tendsto` | Finite-radius contact-pattern probabilities converge to the corresponding global contact-pattern probabilities. |
| `BorelRenewal.localPositiveMargin_mean_tendsto` | For 0 < δ < 1, the expected positive local margin tends to 1-δ as the radius grows. |
| `BorelRenewal.localSignedMargin_positive_mean` | The expected positive local signed margin at radius Q equals windowBase δ Q. |
| `BorelRenewal.localSignedMargin_strict_tail` | The strict upper tail of the local signed margin is windowBase δ Q times exp(-t). |
| `BorelRenewal.localSignedMargin_tail` | The non-strict upper tail of the local signed margin is windowBase δ Q times exp(-t). |

### Supporting-margin conservation and reversal

Complete CA/contact enumerations, shared threshold coordinates and `CAThresholdScales` are explicit arguments. The classical PNT/Mertens scale deductions supplying those arguments are not reproved here.

| Declaration | Plain-language account |
|---|---|
| `CAFrequency.ca_supporting_margin_conservation_of_threshold_scales` | The empirical mean of the global supporting margins tends to α from the three classical threshold-scale limits. |
| `CAFrequency.ca_positive_local_margin_eventually_dominated` | Eventually, at every fixed radius, the positive local margin is at most (1+ε) times the normalized threshold gap. |
| `CAFrequency.ca_threshold_reversal_bound` | Derives the sharp reversal estimate with coefficient 1-α from the classical threshold scales. |
| `CAFrequency.ca_reversal_endpoints_located` | Derives the stated reversal endpoint-location property of the CA slope from the classical threshold scales. |
| `CAFrequency.ca_log_width_le_log_threshold` | The logarithmic width of each complete-CA edge is at most the logarithm of its threshold coordinate. |
| `CAFrequency.ca_faces_eventual_relative_width` | Consecutive contact indices eventually have ratio at most 1+ε for every fixed ε>0. |

### Explicit lower density from weighted prime pairs

CA/contact data, `CAThresholdScales`, `PrimeCountingAsymptotic` and the explicit weighted pair-sieve input are arguments. The published Fouvry–Grupp estimate itself is not formalized.

| Declaration | Plain-language account |
|---|---|
| `CAFrequency.primePairSingularSeries_mean` | The parity-inclusive prime-pair singular series has asymptotic mean one over all positive shifts. |
| `CAFrequency.ca_excess_gap_mean_upper_of_fouvry_grupp` | The weighted pair input bounds the eventual mean positive excess threshold gap by 1-t/(1+3.454t), up to ε. |
| `CAFrequency.ca_contact_density_lower_of_weighted_prime_pairs` | Proves the general weighted-prime-pair lower density bound for an explicit constant B and mean-one singular series S. |
| `CAFrequency.ca_contact_density_lower_3454_of_fouvry_grupp` | From the Fouvry–Grupp pair input, PNT and classical scales, proves the explicit lower contact-density bound with constant 3.454. |

### Strict upper density and jump discrepancy

CA/contact data, `CAThresholdScales` and `MastrostefanoInput` are explicit arguments. Mastrostefano’s prime-window theorem is not reproved here.

| Declaration | Plain-language account |
|---|---|
| `CAFrequency.ca_contact_density_upper_strict` | From Mastrostefano’s input and the classical scales, proves a strict upper contact-density bound 1-d with d>0. |
| `CAFrequency.ca_transition_weighted_large_jumps` | For every M>0, completed faces whose quotients have at least M distinct primes have positive transition-weighted lower mass. |
| `CAFrequency.ca_face_discrepancy` | Within each face, the prime jump is at most the face length, and their difference is at most the exceptional-edge count. |
| `CAFrequency.ca_discrepancy_mean_zero` | The cumulative discrepancy between face lengths and prime-factor jump sizes has vanishing mean under the stated scales and density hypotheses. |

### General arithmetic input interfaces

The exact threshold, prime-window, reversal, crowding and local-ordering hypotheses are shown in each compared signature; no additional hidden axiom is used.

| Declaration | Plain-language account |
|---|---|
| `CAFrequency.ca_density_and_large_jumps_of_threshold_inputs` | Proves the density and large-jump conclusions from the explicit threshold, reversal and crowding hypotheses in its signature. |
| `CAFrequency.ca_density_and_large_jumps_of_prime_window_inputs` | Proves the density and large-jump conclusions from the explicit prime-window, reversal and cleaning/accounting hypotheses in its signature. |
| `CAFrequency.ca_one_prime_zero_skip_of_threshold_inputs` | Proves the one-prime zero-skip conclusion from the explicit threshold, reversal and local-ordering hypotheses in its signature. |

### Restricted-range positive frequencies

For 3/4 < α < 1, the declarations take complete CA/contact data, `CAThresholdScales`, PNT, tie multiplicity, `MastrostefanoInput`, `FourthMomentSieve` and, where named, `GuardMomentSieve`. The divisor-sum deductions supplying these inputs remain external.

| Declaration | Plain-language account |
|---|---|
| `CAFrequency.ca_density_and_large_jumps_of_unweighted_majorant` | Proves the density and large-jump conclusions from the unweighted majorant-moment interface and its other explicit hypotheses. |
| `CAFrequency.ca_density_and_large_jumps_above_three_quarters_of_fourthMomentSieve` | For α>3/4, the fourth-moment and prime-window inputs give positive lower contact density and positive lower large-jump frequency. |
| `CAFrequency.ca_jump_frequencies_above_three_quarters_of_guardMomentSieve` | For α>3/4, the guarded and unweighted sieve inputs give positive lower density, singleton prime-quotient frequency and large-jump frequency. |

### Fixed-window transfer under PG

The exact signature is authoritative. PG, prime-rank PNT, tie multiplicity and classical scales are explicit arguments wherever required; PG is unproved and no exact arithmetic limit is advertised as unconditional.

| Declaration | Plain-language account |
|---|---|
| `CAFrequency.ca_clean_window_margin_uniform` | On bounded clean gap blocks, the actual local supporting margin converges uniformly to the unit-width model margin. |
| `CAFrequency.primeGap_modelMargins_of_PG` | PG gives the joint empirical law of fixed-radius model margins computed from consecutive prime-gap blocks. |
| `CAFrequency.ca_local_margin_weak_of_PG` | Under PG, one local signed supporting margin has the empirical weak limit given by the unit-width model law. |
| `CAFrequency.ca_joint_local_margin_weak_of_PG` | Under PG, every finite collection of local signed margins has the joint empirical weak limit given by the model margin law. |
| `CAFrequency.ca_signed_margin_weak_of_PG` | Under PG, the fixed-radius signed-margin empirical law converges to modelSignedMarginLaw. |
| `CAFrequency.ca_joint_signed_margin_weak_of_PG` | Under PG, the joint fixed-radius signed-margin empirical law converges to modelMarginLaw. |
| `CAFrequency.ca_local_margin_mean_of_PG` | Under PG, the mean positive local margin at fixed radius tends to windowBase(1-α,R).toReal. |

### Global unmarked arithmetic laws under PG

PG (`PrimeGapProductHypothesis`), `PrimeRankAsymptotic`, `ClassicalCAMaxMultiplicityBound`, `CAThresholdScales` and complete CA/contact data are explicit arguments. These are unmarked laws; global continuous margin marks and their joint laws with lengths remain informal.

| Declaration | Plain-language account |
|---|---|
| `CAFrequency.ca_contact_density_of_PG` | Under PG and the stated classical inputs, the empirical contact density tends to α. |
| `CAFrequency.ca_contact_pattern_of_PG` | Under PG, every finite global contact pattern has empirical frequency given by its bilateral-model probability. |
| `CAFrequency.ca_joint_contact_spacing_of_PG` | Under PG, every fixed vector of consecutive contact spacings has the product Borel empirical law. |
| `CAFrequency.ca_joint_prime_jump_of_PG` | Under PG, every fixed vector of prime-factor jump sizes has the product Borel empirical law. |
| `CAFrequency.ca_coupled_contact_spacing_and_prime_jump_of_PG` | Under PG, the coupled spacing/jump word law is concentrated on equal words and has the product Borel mass. |
| `CAFrequency.ca_zero_skip_frequencies_of_PG` | Under PG, both the singleton-face frequency and the singleton prime-quotient frequency tend to exp(α-1). |
| `CAFrequency.ca_first_moments_of_PG` | Under PG, the empirical first moments of both contact spacings and prime-factor jumps tend to 1/α. |
