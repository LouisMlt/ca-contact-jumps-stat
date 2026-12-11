# Contact Density and a Conditional Borel Law in Colossally Abundant Contact Sets

Lean 4 companion for Paper II by Louis Milhiet. The proposed GitHub repository name is `ca-contact-statistics`. The arithmetic model uses the complete numerical sequence of classical colossally abundant states, including all maximizing ties. [Paper I](https://ai.vixra.org/abs/2611.0057) · [Paper I code](https://github.com/LouisMlt/ca-contact-jumps)

## Recovered source

[`borel-renewal/`](borel-renewal/) is a complete Lake project for the stochastic Borel renewal law of the global bilateral integrated exponential walk. It includes the finite-hull volume and probability results, the Palm product law and independent halves, contact intensity, and lattice density and zero-skip frequencies. The original source and evidence were recovered from either continuity pack. Both ZIPs contain the same nested archive, with SHA-256 `29e95dfd6107d7618246e701247f6d453a2841d6da2367af1ec0c2a2a95ded3a`.

The archived build completed 3,242 jobs. Its declaration inventory records only the standard axioms `propext`, `Classical.choice` and `Quot.sound` for the principal results. The recovered files were checked byte for byte against the nested archive. The build was run when that archive was produced. [Stochastic build instructions](borel-renewal/README.md) · [Archived build](borel-renewal/reports/build.log) · [Exact types and axioms](borel-renewal/reports/declarations-and-axioms.log)

## Verification scope for manuscript v1.1

The final Paper II status report refers to a later `paper-ii-final-source.tar.gz` snapshot with both Lake projects and final build and replay evidence. That archive is required to complete the companion. The table distinguishes the files in this checkout from results recorded in the final status report.

| Manuscript result | Source and verification status |
|---|---|
| Theorem 1 and the arithmetic bounds in Theorem 2 | The final status report records proofs of margin conservation and domination, the lower bound with coefficient 3.454, the strict upper bound and transition-weighted large-jump abundance under their stated classical and sieve premises. Arithmetic source recovery is pending. |
| Theorem 3, unmarked bilateral renewal | The recovered project includes `BorelRenewal.palm_borel_faceLength_product`, `BorelRenewal.palm_borel_halves_independent` and `BorelRenewal.contact_probability_eq`. The later stochastic local-margin and pattern modules are pending recovery. |
| Theorem 4, unmarked conditional arithmetic law | The final status report records `CAFrequency.ca_arithmetic_borel_law_of_PG` with density, spacing and prime-factor word laws, both singleton frequencies and both first moments. Its inputs are PG, PNT, classical tie multiplicity and Mertens's product theorem. Arithmetic source recovery is pending. |
| Theorems 3 and 4, exponential margin marks | The manuscript gives mathematical proofs. Lean formalization of the full marked stochastic product law, the global arithmetic margin law and the joint arithmetic law of words and endpoint margins remains outside the recorded verification scope. |

The final status report also records the standalone restricted-range declaration `CAFrequency.ca_jump_frequencies_above_three_quarters_of_guardMomentSieve` with explicit averaged sieve premises. The analytic source-to-premise arguments are external mathematics.

## Source layout

The companion follows Paper I's README, citation metadata, pinned dependencies, and `audit/`, `scripts/` and `reports/` layout. Each Lake project keeps its own audit and build files. The final snapshot has sibling `borel-renewal/` and `ca-contact-frequency/` directories for cross-project replays, with final evidence under `reports/final-pass/`.

Both projects pin Lean 4.35.0 and Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. The arithmetic project uses Paper I revision `7e68dcda685b774c8b26d635eadc74e3e00c1a47`.
