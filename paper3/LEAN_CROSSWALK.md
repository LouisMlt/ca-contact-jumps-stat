# Paper III v0.5 ↔ Lean branch (`paper-iii-critical`, c17d689)

v0.5 note: the main text is shortened and Figures 1–2 are simplified; detailed numerics are Appendix A, the second-order clean-pair expansion is Appendix B (Lemma 7, not formalized), the Lean comparison is Appendix C, and the conditional/near-critical material is Appendix D. Theorem numbers 1–6 and Proposition numbers 1–2 are unchanged. No new kernel replay is claimed for v0.5.

Source of Lean names: `PAPER_III_LEAN_STATUS.md`, `PAPER_III_ALIGNMENT_AUDIT.md` and the declaration reports on `refs/remotes/omm/paper-iii-critical`.
GitHub Actions public API check on 2026-12-30: workflow run for commit `c17d6892b523c06645f77d4a28a18cd70456ff5f` completed with conclusion **success**. The checked-in `reports/verification.log` is older (last updated at commit `443ae67`, 12 Dec) and does not cover the Paper III commits; the branch `scripts/verify.sh` does include `audit/PaperIII.lean`, `audit/PaperIIIModel.lean`, `audit/PaperIIIStatistics.lean`, `audit/PaperIIINearCritical.lean` and their kernel replays.

## Theorem-number crosswalk: v0.2 → v0.3 (retained; v0.5 keeps the same theorem numbers)

| v0.2 result | v0.3 result | v0.3 number |
|---|---|---|
| Lemma 1 full-sequence estimates | unchanged | Lemma 1 |
| Theorem 1 clean-prime expansion | unchanged | Theorem 1 |
| Lemma 2 tie exclusion | moved | Lemma 4 |
| Theorem 2 cofinal positive-curvature contacts | moved | Theorem 3 |
| Lemma 3 index gaps and factor counts | moved | Lemma 5 |
| Proposition 1 model rate | moved | Proposition 2 |
| Theorem 3 PG fixed-window limit | moved | Theorem 6 |
| Corollary 1 PG completed-face divergence | replaced by unconditional statement | Corollary 1 (new proof) |
| Lemma 4 quantitative envelope | moved | Lemma 6 |
| Theorem 4 arithmetic margin asymptotics | unchanged | Theorem 4 |
| Proposition 2 unrestricted supports/divisibility | moved | Proposition 1 |
| Theorem 5 quantitative $P_k$ geometry | unchanged | Theorem 5 |
| Lemma 5 sieve anti-concentration | moved | Lemma 2 |
| Lemma 6 margin collapse | moved | Lemma 3 |
| Theorem 6 unconditional critical sparsity | moved | Theorem 2 (boxed) |
| Corollary 2 principal families without PG | widened to completed-face consequences | Corollary 2 |

## Declaration map

| v0.3 item | Lean declarations / premises |
|---|---|
| Lemma 1 | `PaperIII.higherCriticalPairs_sharp_card_bound`, `ca_exceptional_edges_sharp_bound`, `ca_index_prime_count_sharp_error`, `ca_time_chebyshev_sharp_error`; classical tie bound external |
| Theorem 1 | `ca_clean_pair_expansion_uniform`, `tendsto_clean_width_ratio` |
| Lemma 2 (sieve) | `primeSlabAntiConcentration_of_selberg`, `tuple_singular_series_second_moment_all_orderings`, `prime_gap_weak_limit_hyperplane_null` |
| Lemma 3 (collapse) | `critical_margin_collapse`, `critical_slow`, `pack_margins`, `mean_margin_zero` |
| Theorem 2 (main) | `ca_density_zero_of_margin_collapse`, `ca_critical_density_zero`, `ca_shortFaceExpansion`, `density_zero_of_slab_and_expansion` (helper not individually in audit/PaperIII.lean, but in the transitive proof of `ca_critical_density_zero`), `no_supercritical_contacts` |
| Lemma 4 (tie exclusion) | `contact_unique_of_concave_triple`, `eventually_contact_unique` |
| Theorem 3 (cofinal κ>0) | `ca_positive_curvature_unbounded_jumps`, `ca_positive_curvature_density_upper_strict` |
| Lemma 5 (gaps) | `ca_unique_endpoints_face_discrepancy`, `ca_cumulative_exceptional_faces_small`, `ca_late_bounded_jump_spacing` |
| Corollary 1 (unconditional faces) | combines `completed_faces_of_cofinal_contacts` (takes `hcof` and full-hull zero density `hd`) with `ca_critical_density_zero`; no single critical/sieve wrapper exists yet (proof term sketched in the swarm T1 report) |
| Corollary 2 (principal families) | `ca_principal_families_sparse`, `ca_arithmetic_families_cofinal`, `ca_max_preserving_cofinal`, `ca_arithmetic_families_completed_faces`, `ca_max_preserving_completed_faces`, `ca_arithmetic_families_cutoff_faces` |
| Lemma 6 (envelope) | `ca_log_mertens_correction`, `ca_unconditional_quantitative_log_scales_of_prime_endpoints`, `ca_rh_quantitative_log_scales_of_prime_endpoints`, `ca_general_slope_mean_value`, `logSlopeEnvelope_eq_log`, `ca_log_slope_quantitative_unconditional`, `ca_log_slope_quantitative_of_rh_inputs` |
| Theorem 4 | `ca_arithmetic_mean_margin_equivalent`, `ca_arithmeticPower_mean_margin`, `ca_arithmeticLogPower_mean_margin`, `ca_arithmetic_face_locality`, `ca_arithmetic_RH_face_length`, `ca_arithmetic_RH_contact_count_lower_at_incoming_threshold` |
| Proposition 1 | `ca_robin_hulls_eq`, `ca_robin_support_positive_intercept_parameter`, `ca_max_preserving_unique`, `ca_max_preserving_divisibility`, `ca_robin_hulls_bounded_of_violation` |
| Theorem 5 | `ca_max_preserving_gap_ramanujan`, `ca_max_preserving_fitted_slope_ramanujan`, `ca_max_preserving_mean_margin_ramanujan`, `ca_max_preserving_count_log_lower`, `ca_ramanujan_bounds_through_ties` |
| §6.3 XA records | `robinRatio_lt_max_between_ca`, `xa_iff_ca_tail_record`, `ca_record_of_positive_intercept_parameter`, `ca_record_iff_earliest_of_zero_intercept`, `eventually_max_preserving_XA`, `ca_max_preserving_XA_limits` |
| Proposition 2 (model rate) | `window_contact_eq_exp_mul_survival_sq`, `critical_window_contact_equivalent`; external `VysotskyCriticalPersistence` |
| Theorem 6 (PG) | `ca_window_margin_weak_of_PG`, `ca_window_contact_frequency_of_PG`, `ca_density_zero_of_PG`, `window_model_contact_extinction` |
| §8 near-critical | `borel_stirling_equivalent`, `borelRate_near_critical`, `borel_contact_rooted_converges`, `contact_rooted_scaled_tail`, `transition_borel_chiSquaredOne`, `critical_density_window_bound`, `critical_density_window_rate` |
| §9 numerical study | not formalized (external numerical script) |

## Statement alignments applied in v0.3

- Sieve proof now discards roots below $X/(\log X)^2$, matching `primeSlabAntiConcentration_of_selberg` (previously the manuscript wrote $X/\log X$; both are valid, the Lean cutoff is stronger).
- Near-critical bridge now states the Lean form $D_N\le d_R(1)+\Delta_{N,R}$ when all available left indices are used; it explicitly records that discarding initial windows gives the weaker $+O(R/N)$ bound.
- The phrase claiming no formal verification is now qualified to refer to the present revision; `NOTATION.md` records the v0.3 symbol changes ($\psi,\Lambda,e^\gamma,\theta$) that the v0.1 ledger does not yet use.

## Remaining reconciliation items

1. The ledger is written against draft v0.1; add a symbol/theorem-number crosswalk or update the Lean docstrings when syncing v0.3.
2. Add a single Lean wrapper for the new unconditional Corollary 1 if it is to be registered as a named theorem.
3. The statement “almost surely no bilateral global lattice contact at criticality” is not a separate Lean declaration; only `window_model_contact_extinction` and finite-window results are listed.
4. External/argument premises remain arguments, not proved declarations: `CAThresholdScales`, `ClassicalCAMaxMultiplicityBound`, `PrimeRankAsymptotic`, `PrimeCountingAsymptotic`, `MastrostefanoInput`, `PrimeGapProductHypothesis`, `SelbergTupleUpperBound`, `TupleSingularSeriesMajorant`, `TotientRatioPowerMean`, `QuantitativePrimeEndpoints`, `CAQuantitativeLogScales`, `CARamanujanUniqueStateBounds`, `CARamanujanOrderOneBounds`, `RHPrimeCountingError`, `VysotskyCriticalPersistence`, `StrictRobinOnTail`, XA `hinitial`, near-critical discrepancy `hΔ`, finite-hull violation `hbad`. `CARobinDeficitLimit` is derivable from `CAQuantitativeLogScales`/`CARamanujanOrderOneBounds` via `ca_robin_deficit_of_unconditional_log_scales`/`robinDeficit_tendsto_zero_of_ramanujan`, though downstream signatures still accept it. Standard axioms alone do not prove any premise inhabited.
5. Theorem 5 declarations in Lean carry extra numeric side conditions `hc : 0 < ramanujanLowerConstant γ` and `hC : ramanujanLowerConstant γ ≤ ramanujanUpperConstant γ`; they were not packaged/discharged in the branch and must be supplied for the $c_1,c_2$ specialization.
6. `Regular` in Lean requires $C^2$ and $f'>0$ on the whole ray from `log 55440`; the v0.3 phrase “on a tail” should be read with the global convention of §1–2 or a localized wrapper added.
7. `audit/PaperIII.lean` does not individually audit `density_zero_of_slab_and_expansion`; add it explicitly or mark it transitively covered. The audited near-critical name is `transition_borel_chiSquaredOne`.
8. Window-radius convention: the model declarations use Lean radius `Q` with manuscript $R=Q+1$; the CA window declarations name their parameter `R` and document radius `R+1` (manuscript $R_{\mathrm{man}}=r+1$ for Lean parameter $r$). Lean zero-based vertex index `i` carries manuscript weight `i+1`. Appendix C now states this explicitly, and its declaration table is labeled as a selected map rather than an exhaustive one.

## Palomar inventory on c17d689

- 158 regular `.lean` files: **59 with `module`, 99 without**. Breakdown: `borel-renewal` 32/34; `ca-contact-frequency` other 18/67; Paper III library/root 9/53; Paper III audits 0/4.
- No file exceeds 10,000 lines; largest Paper III module is well below the cap.
- Missing Palomar artifacts: `Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml`.
- Challenge imports are restricted to Lean core or pinned allowlisted Mathlib/Tau Ceti/CSLib closure, so the main theorem must be restated self-containedly; Solution may import the full project and pinned Paper I dependency. Static closures: `PaperIII.Sparsity` touches 47 local modules / 24 non-module / 7 Paper I external imports; `PaperIII.FamilyFaces` touches 58 / 32 / 7.
- The pinned Paper I dependency at `7e68dcda685b774c8b26d635eadc74e3e00c1a47` has 26/26 non-module Lean files; after local module migration, a module `Solution.lean` cannot import this non-module closure until a modular Paper I pin is used or the dependency is removed.
- No root licence file, `Challenge.lean`, `Solution.lean`, `comparator.json` or `formalization.yaml` exists at `c17d689`; the nested project `ca-contact-frequency/` can be selected, but the licence must stay at repository root and all contained files still count.
- Local VM has Lean 4.33.1 while branch pins 4.35.0; CI run 51838121908 for c17d689 succeeded. Artifact ZIP content was not inspected (HTTP 401).
