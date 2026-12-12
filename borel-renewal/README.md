# Borel renewal law for the integrated exponential walk

An independent Lean 4 and Mathlib verification of the random-model theorem in the manuscript. The model uses a bilateral product of unit exponential measures, the integrated slope walk, and the global least concave majorant of its integer data. Conditioning is at a specified contact.

## Verification status

| Claim | Lean status |
| --- | --- |
| Green residual coordinates and all-dimensional volume (8) | Fully verified |
| Exact finite-hull partition formula (7), including the four positional weights | Fully verified |
| Matched-window marked probabilities and their passage to the global hull | Fully verified |
| Borel normalization and mean | Fully verified |
| Joint two-sided Borel renewal law (21) and independence of both half-sequences | Fully verified |
| Stationarity, contact intensity and almost-sure lattice density, and zero-skip frequency | Fully verified |
| The manuscript's generating-function pole proof (9)–(11) and its renewal-convolution route (15)–(19) | Audited on paper. The Lean proof uses the cyclic volume argument and the matched-window probability identity. |

The contact intensity and lattice density declarations cover `0 < δ < 1`. The Palm product law covers `0 ≤ δ < 1`, including the degenerate case `δ = 0`. No conclusion is conditional on external mathematical hypotheses. The mathematical audit found no disproved claim in the requested set. [Mathematical audit](AUDIT.md)

## Main declarations

- `palm_borel_faceLength_product` gives the joint law of the **entire** sequence of positive maximal face lengths indexed by `ℤ`. Index zero is the first face to the right of the conditioned contact. Index minus one is the first face to the left. `borelLengthDistribution_singleton` gives the displayed Borel mass for each positive length. `palm_borel_halves_independent` gives independence of the two half-sequences as random functions. [Renewal.lean](BorelRenewal/Renewal.lean)
- `bilateral_integrated`, `globalHull_face_eq`, and `globalHull_face_slope_drop` connect the coordinate process and the enumerated contacts to the actual maximal affine pieces of the global least concave majorant. [Bilateral.lean](BorelRenewal/Bilateral.lean) · [Faces.lean](BorelRenewal/Faces.lean)
- `contactField_stationary`, `contactIntensity_eq`, and `ae_lattice_contact_density` give stationarity, intensity `1 - δ`, and almost-sure contact density `1 - δ` in increasing lattice windows from any fixed integer origin. [Stationary.lean](BorelRenewal/Stationary.lean) · [Intensity.lean](BorelRenewal/Intensity.lean) · [Density.lean](BorelRenewal/Density.lean)
- `zero_skip_palm_probability` and `ae_zero_skip_frequency_at_contacts` give the Palm probability and almost-sure per-face frequency `exp (-δ)`. The frequency result applies in either direction, and to any fixed injective selector of face indices. [Intensity.lean](BorelRenewal/Intensity.lean) · [Frequencies.lean](BorelRenewal/Frequencies.lean)
- `volume_residualPolytope_cayley` and `finite_hull_probability` prove the finite milestones for the manuscript's polytope and for the original ordered exponential sample. [Green.lean](BorelRenewal/Green.lean) · [OrderedInput.lean](BorelRenewal/OrderedInput.lean)

The verification reports include the exact theorem types and kernel dependencies. [Declarations and axioms](reports/declarations-and-axioms.log) · [Clean build log](reports/build.log)

## Finite-radius margins

`localSignedMargin_eq_secants` identifies the signed margin with the left-minus-right extremal secants of the integrated walk. `localSignedMargin_tail` and `localSignedMargin_strict_tail` give the exponential tail with prefactor equal to the local contact probability. `localSignedMargin_positive_mean` gives the same prefactor for the positive mean, and `localPatternEvent_tendsto` takes finite patterns to the global hull. [Types and kernel axioms](reports/local-margin-declarations.log)

## Proof of the renewal law

Fix a word of marked faces and pad each end by the same number of intervals. The left and right outside paths determine two nonnegative secant offsets. Given those outside paths, the independent exponential increments at the cuts have explicit tail probabilities. Their exponents telescope with the internal exponential density, leaving a common factor depending only on the two outside paths and a Borel mass for each marked face. The empty word is the event of a single marked contact with the same outside padding.

As the windows grow, the marked events decrease to their global versions. The common outside factor converges to the probability of contact, so the unconditional word probability is the contact probability times the product of the Borel masses. Coercivity and almost-sure absence of collinear triples identify these words with actual consecutive maximal faces. Dividing by the positive contact probability gives the Palm cylinder law. Equality on all finite-coordinate restrictions gives the infinite product measure.

Partitioning by the next contact gives normalization. Comparing normalized Borel series at two parameter values gives the mean by differentiation. Partitioning by the unique half-open gap covering the origin gives the reciprocal-mean formula for the intensity. The strong law for the product sequence gives per-face frequencies and, by counting the contacts reached within a lattice window, the lattice density.

## Reproduce the build

Use the repository-root commands for the same verification as GitHub Actions. They install the pinned Lean toolchain, fetch the exact commits from the Lake manifests, build both projects, compare the declaration audits with the committed reports and replay the proof modules. The stochastic project shares the pinned Mathlib checkout and cache with the arithmetic project. [Clean build instructions](../README.md#reproduce-the-ci-verification)

To inspect the stochastic results after setup, run the following from this subdirectory.

```sh
lake build
lake env lean audit/Declarations.lean
lake env lean audit/LocalMargins.lean
```

GitHub Actions publishes the fresh build, audits and kernel replay logs on each run page. [Workflow runs](https://github.com/LouisMlt/ca-contact-jumps-stat/actions/workflows/verify-lean.yml)
