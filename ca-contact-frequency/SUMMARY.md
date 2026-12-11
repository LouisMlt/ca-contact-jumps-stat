# Verification summary

## Previously established

- The independent Lean Borel project verifies the two-sided Palm product law for \(0\le\delta<1\), the independence of the half-sequences, the finite volume and probability formulae, and intensity, lattice density and zero-skip frequencies for the ranges stated in its declarations. [Borel declaration and axiom log](../borel-renewal/reports/declarations-and-axioms.log)
- The research brief reports a separate near-endpoint arithmetic development on branch `positive-contact-density`, with `ca_charging_of_external_inputs`, `positiveDensity_of_external_inputs` and `endpointDensity_of_external_inputs` in `Mertens.lean`. Its reported bounds are \(\liminf D_N\ge 1-1152C(1-\alpha)\) and \(D_N(k,1)\to1\) under the stated external inputs. That checkout and its verification log were absent from the available workspace and public branches, so this round could not replay or modify them.
- The public all-ties baseline supplies the checked optimizer, contact uniqueness, contact enumeration, divisibility and finite local slope bounds. Its original cofinal large-jump target rebuilds under its explicit quantitative Maynard premise. [Public baseline](https://github.com/LouisMlt/ca-contact-jumps/tree/7e68dcda685b774c8b26d635eadc74e3e00c1a47)

## This project

| Result | Status |
| --- | --- |
| All-ties CA tail and exact contact enumerations | Fully verified |
| Global support geometry, shared thresholds and exact slopes, disjoint face charging, two-sided maximal inequality, negligible spoiled log windows and finite counting | Fully verified as stated |
| Positive lower density of genuine contacts and positive lower frequencies of prime zero-skip quotients and \(W\ge M\) | Verified with the separate analytic premises in the declaration types |
| Verification of the published analytic inputs or discharge of their CA asymptotic transfer into the final Lean theorems | Unfinished |
| Unconditional improvement below \(3/4\), positive frequency at each exact \(M\ge2\), full arithmetic Borel transfer | Open |
| Identification of edge-mass tightness with uniform integrability under edge sampling | Incorrect in general. Corrected in the audit |

[Audit](AUDIT.md) · [Research notes](RESEARCH.md) · [Exact declarations and axioms](reports/declarations-and-axioms.log)

The verification build rebuilt the project from source in a fresh directory using the pinned dependency cache. Each of the 16 source modules also passed Lean kernel replay against its imported environment. [Build](reports/build.log) · [Kernel replay](reports/kernel-replay.log) · [Public baseline build](reports/public-baseline-build.log)
