# Contact Density and Conditional Jump Statistics in Fixed-Level Colossally Abundant Contact Sets

Lean 4 companion for Paper II by Louis Milhiet. The two recovered projects include the stochastic Borel renewal proof and earlier arithmetic reductions for contact density and prime-factor jump frequencies on the complete all-ties CA sequence. The later arithmetic PG theorem and the other manuscript results are documented with their verification status. [Paper I article](https://ai.vixra.org/abs/2611.0057) · [Paper I Lean repository](https://github.com/LouisMlt/ca-contact-jumps)

## Code and verification

| Lake project | Recovered proofs | Evidence shipped here |
|---|---|---|
| [`borel-renewal/`](borel-renewal/) | Finite-hull volume and exact partition probabilities, bilateral Palm Borel product law and independent halves, intensity, lattice density, and zero-skip frequency | [Build](borel-renewal/reports/build.log) · [Exact types and axioms](borel-renewal/reports/declarations-and-axioms.log) · [Rebuild instructions](borel-renewal/README.md) |
| [`ca-contact-frequency/`](ca-contact-frequency/) | Genuine contact enumeration and hull geometry, positive lower contact density and large-jump frequencies from prime-window inputs, and prime-quotient zero-skip frequency from threshold and guard inputs | [Build](ca-contact-frequency/reports/build.log) · [Kernel replay](ca-contact-frequency/reports/kernel-replay.log) · [Exact types and axioms](ca-contact-frequency/reports/declarations-and-axioms.log) · [Rebuild instructions](ca-contact-frequency/README.md) |

Both projects pin Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The arithmetic project uses Paper I at `7e68dcda685b774c8b26d635eadc74e3e00c1a47`. The logs are from the recovered source archives. [Source provenance and replay scope](PAPER_II_LEAN_STATUS.md#source-provenance-and-reproducibility)

## Paper II results

- [Mathematical results and proof summaries](PAPER_II_VERIFIED_RESULTS.md) follows manuscript v1.1 and includes the separate result for $3/4<\alpha<1$.
- [Lean status and declaration inventory](PAPER_II_LEAN_STATUS.md) identifies source present in this repository, results recorded by the later Lean pass, and the manuscript's mathematical extensions.
- [Analytic premises](PAPER_II_ANALYTIC_PREMISES.md) states the prime-gap hypothesis, classical arithmetic inputs and the two published sieve inputs used in the paper.

The final `paper-ii-final-source.tar.gz` snapshot is still missing. It is the recorded source for the conservation and quantitative density theorems, the sharper $\alpha>3/4$ frequency implication, the fixed-radius stochastic results, and the end-to-end arithmetic Borel law under PG. The full marked laws in v1.1 have mathematical proofs in the manuscript and lie beyond the recorded Lean pass.
