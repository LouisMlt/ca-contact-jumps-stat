# Contact Density and a Conditional Borel Law in Colossally Abundant Contact Sets

Lean 4 companion for Paper II by Louis Milhiet. The arithmetic model uses the complete numerical sequence of classical colossally abundant states, including all maximizing ties. [Paper I](https://ai.vixra.org/abs/2611.0057) · [Paper I code](https://github.com/LouisMlt/ca-contact-jumps)

## Verification scope for manuscript v1.1

This README records the prior verification pass and the additions in v1.1. The source archive and its logs are pending import into this repository.

| Manuscript result | Prior Lean verification |
|---|---|
| Theorem 1 and the arithmetic bounds in Theorem 2 | The previous snapshot checked margin conservation and domination, the lower bound with coefficient 3.454, the strict upper bound and transition-weighted large-jump abundance under their stated classical and sieve premises. |
| Theorem 3, unmarked bilateral renewal | The previous snapshot checked the bilateral Palm Borel product law and contact intensity. |
| Theorem 4, unmarked conditional arithmetic law | `CAFrequency.ca_arithmetic_borel_law_of_PG` checked density, spacing and prime-factor word laws, both singleton frequencies and both first moments. Its inputs are PG, PNT, classical tie multiplicity and Mertens's product theorem. |
| Theorems 3 and 4, exponential margin marks | The manuscript gives mathematical proofs. The previous Lean snapshot did not include the full marked stochastic product law, the global arithmetic margin law or the joint arithmetic law of words and endpoint margins. |

The standalone restricted-range declaration `CAFrequency.ca_jump_frequencies_above_three_quarters_of_guardMomentSieve` uses explicit averaged sieve premises. The analytic source-to-premise arguments are external mathematics.

## Source layout

The prior archive contains sibling `borel-renewal` and `ca-contact-frequency` Lake projects, exact declaration and axiom inventories, and build and kernel replay logs. Both projects pin Lean 4.35.0 and Mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. The arithmetic project uses Paper I revision `7e68dcda685b774c8b26d635eadc74e3e00c1a47`.
