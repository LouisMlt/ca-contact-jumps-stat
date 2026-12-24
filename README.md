# Contact Density and Conditional Jump Statistics in Fixed-Level Colossally Abundant Contact Sets

[![Lean build and kernel replay](https://github.com/LouisMlt/ca-contact-jumps-stat/actions/workflows/verify-lean.yml/badge.svg?branch=main)](https://github.com/LouisMlt/ca-contact-jumps-stat/actions/workflows/verify-lean.yml)

Lean 4 companion for Paper II. It includes the stochastic Borel renewal theorem, the exact arithmetic Borel law under PG, and quantitative contact-density and jump-frequency results from explicit sieve inputs. The arithmetic code retains the complete CA sequence with all maximizing ties. [Paper I article](https://ai.vixra.org/abs/2611.0057) · [Paper I Lean repository](https://github.com/LouisMlt/ca-contact-jumps)

## Code and verification

| Lake project | Formal results | Verification |
|---|---|---|
| [`borel-renewal/`](borel-renewal/) | Finite-hull volume and exact partition probabilities, bilateral Palm Borel product law and independent halves, intensity, lattice density, and zero-skip frequency | [Earlier build log](borel-renewal/reports/build.log) · [Exact types and axioms](borel-renewal/reports/declarations-and-axioms.log) · [Rebuild instructions](borel-renewal/README.md) |
| [`ca-contact-frequency/`](ca-contact-frequency/) | Genuine contact enumeration and hull geometry, positive lower contact density and large-jump frequencies from prime-window inputs, and prime-quotient zero-skip frequency from threshold and guard inputs | [Earlier build log](ca-contact-frequency/reports/build.log) · [Earlier kernel replay log](ca-contact-frequency/reports/kernel-replay.log) · [Exact types and axioms](ca-contact-frequency/reports/declarations-and-axioms.log) · [Rebuild instructions](ca-contact-frequency/README.md) |

Both projects pin Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The arithmetic project uses Paper I at `7e68dcda685b774c8b26d635eadc74e3e00c1a47`. The links above give the exact declaration types and their mathematical premises.

## Paper II results

- [Lean verification status](PAPER_II_LEAN_STATUS.md)
- [Mathematical results and proof summaries](PAPER_II_VERIFIED_RESULTS.md)
- [Analytic premises and references](PAPER_II_ANALYTIC_PREMISES.md)
- [Conditional arithmetic Borel law under PG](ca-contact-frequency/reports/fixed-window-pg-declarations.log)
- [Quantitative lower density from the weighted prime-pair sieve](ca-contact-frequency/reports/quantitative-density-declarations.log)

## Paper III results

The arithmetic project also builds the dedicated `PaperIII` library. It verifies the general slope expansion, critical margin collapse and zero-density theorem from the classical analytic inputs. The density proof includes tied CA states and uses neither RH nor PG. [Status ledger](PAPER_III_LEAN_STATUS.md) · [Manuscript alignment audit](PAPER_III_ALIGNMENT_AUDIT.md)

## Reproduce the CI verification

Run these commands from the repository root in a fresh checkout with Bash, Python 3, Git, ripgrep, elan and network access. The dependency script reads the committed Lake manifests and shares one pinned Mathlib checkout and cache across both projects.

```sh
elan toolchain install "$(cat borel-renewal/lean-toolchain)"
python3 scripts/verification_dependencies.py --fetch
(cd borel-renewal && lake exe cache get)
bash scripts/verify.sh
```

The root verification script builds both projects and checks the exact, unmodified Paper I dependency and both Mathlib pins before and after the build. It compares regenerated theorem statements, printed premises and axiom dependencies with the committed reports. It replays every local proof module and the cross-project arithmetic Borel module with the pinned Lean kernel. CI runs on pushes and supports manual dispatch. It publishes the fresh logs, commit, pins and source hashes as the `lean-verification-<commit>` artifact on the run page. Local verification writes fresh logs to `reports/ci/`. The logs linked in the project table record earlier checks. [GitHub Actions runs](https://github.com/LouisMlt/ca-contact-jumps-stat/actions)

To cite the formalization, use the repository title and the commit you verified.
