module

public import CAFrequency.CAPrimeAlignment
public import CAFrequency.PrefixCutoff

@[expose] public section

open Filter FixedLevelFaithful
open scoped BigOperators Topology

namespace CAFrequency

noncomputable section

def SimplePrimeRun (a : ℕ → ℕ) (m i : ℕ) : Prop :=
  ∀ j < m, ∃ p, SimpleFreshPrimeEdge a (i + j) p

private theorem mem_exceptionalCAEdges {a : ℕ → ℕ} {N i : ℕ} :
    i ∈ exceptionalCAEdges a N ↔ i < N ∧ ¬ ∃ p, SimpleFreshPrimeEdge a i p := by
  classical
  simp [exceptionalCAEdges]

theorem simplePrimeRun_prefix_count {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ} {B : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hB : ClassicalCAMaxMultiplicityBound B) (hsc : CAThresholdScales a z γ) (m : ℕ)
    (ε : ℝ) (hε : 0 < ε) : ∀ᶠ N in atTop,
      ∃ G : Finset ℕ, G ⊆ Finset.range N ∧ (∀ i ∈ G, SimplePrimeRun a m i) ∧
        (N : ℝ) - (G.card : ℝ) ≤ ε * (N : ℝ) := by
  classical
  have hcount := exceptionalCAEdges_density_zero ha hz hB hsc
  have hshift : Tendsto (fun N => N + m) atTop atTop :=
    tendsto_atTop_mono (fun N => Nat.le_add_right N m) tendsto_id
  have hoffset := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (m : ℝ)
  have hratio : Tendsto (fun N : ℕ => ((N + m : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
    have H := hoffset.const_add (1 : ℝ)
    simp only [mul_zero, add_zero] at H
    refine H.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    simp only [Function.comp_apply, Nat.cast_add]
    field_simp [hN0]
  have hlim := ((hcount.comp hshift).mul hratio).const_mul (m : ℝ)
  simp only [zero_mul, mul_zero] at hlim
  filter_upwards [hlim.eventually (Iio_mem_nhds hε), eventually_ge_atTop (1 : ℕ)] with N hN hN1
  let T := Finset.range N
  let G := T.filter (SimplePrimeRun a m)
  let E := exceptionalCAEdges a (N + m)
  let D (j : ℕ) := E.image (fun i => i - j)
  have hsub : T \ G ⊆ (Finset.range m).biUnion D := by
    intro i hi
    obtain ⟨hiT, hiG⟩ := Finset.mem_sdiff.mp hi
    have hin : i < N := Finset.mem_range.mp hiT
    have hbad : ¬ SimplePrimeRun a m i := fun h => hiG (Finset.mem_filter.mpr ⟨hiT, h⟩)
    have hex : ∃ j, j < m ∧ ¬ ∃ p, SimpleFreshPrimeEdge a (i + j) p := by
      by_contra! h
      exact hbad (fun j hj => h j hj)
    obtain ⟨j, hj, hj'⟩ := hex
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, Finset.mem_image.mpr ?_⟩
    exact ⟨i + j, mem_exceptionalCAEdges.mpr ⟨by omega, hj'⟩,
      Nat.add_sub_cancel _ _⟩
  have hg := Finset.filter_subset (s := T) (p := SimplePrimeRun a m)
  have hcard := (Finset.card_le_card hsub).trans
    (Finset.card_biUnion_le_card_mul (Finset.range m) D E.card (fun _ _ => Finset.card_image_le))
  rw [Finset.card_sdiff_of_subset hg, Finset.card_range, Finset.card_range] at hcard
  have hcard' : (N : ℝ) - (G.card : ℝ) ≤ (m : ℝ) * (E.card : ℝ) := by
    have hle : G.card ≤ N := (Finset.card_le_card hg).trans_eq (Finset.card_range _)
    exact_mod_cast hcard
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hNm : ((N + m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show N + m ≠ 0 by omega)
  change (m : ℝ) * (((E.card : ℝ) / ((N + m : ℕ) : ℝ)) * (((N + m : ℕ) : ℝ) / (N : ℝ))) < ε at hN
  have hsmall : (m : ℝ) * (E.card : ℝ) < ε * (N : ℝ) := (div_lt_iff₀ hN0).mp (by
    convert hN using 1
    field_simp [hN0.ne', hNm])
  exact ⟨G, hg, fun i hi => (Finset.mem_filter.mp hi).2, hcard'.trans hsmall.le⟩

/-- The prime number theorem in prime-rank form. The rank starts at zero. -/
def PrimeRankAsymptotic : Prop :=
  Tendsto (fun j : ℕ => (j : ℝ) / ((primeAt j : ℝ) / Real.log (primeAt j : ℝ))) atTop (𝓝 1)

def caPrimeRank (z : ℕ → ℝ) (i : ℕ) : ℕ := Nat.count Nat.Prime ⌊z i⌋₊

theorem primeAt_caPrimeRank_eq_of_simpleFreshPrimeEdge {a : ℕ → ℕ} {z : ℕ → ℝ} {i p : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (h : SimpleFreshPrimeEdge a i p) : primeAt (caPrimeRank z i) = p := by
  rw [caPrimeRank, threshold_eq_prime_of_freshPrimeEdge ha hz h.1, Nat.floor_natCast]
  obtain ⟨j, _, hj⟩ := Nat.exists_lt_card_nth_eq h.1.1
  rw [← hj, Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime]
  rfl

theorem caPrimeRank_injOn_simpleFreshPrimeEdge {a : ℕ → ℕ} {z : ℕ → ℝ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z) :
    Set.InjOn (caPrimeRank z) {i | ∃ p, SimpleFreshPrimeEdge a i p} := by
  rintro i ⟨p, hp⟩ j ⟨q, hq⟩ he
  have hpq : p = q := by
    rw [← primeAt_caPrimeRank_eq_of_simpleFreshPrimeEdge ha hz hp,
      ← primeAt_caPrimeRank_eq_of_simpleFreshPrimeEdge ha hz hq, he]
  subst q
  exact simpleFreshPrimeEdge_unique_index ha hz hp hq

theorem caPrimeRank_upper_of_primeRankAsymptotic {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hpnt : PrimeRankAsymptotic) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ i in atTop, (∃ p, SimpleFreshPrimeEdge a i p) → (caPrimeRank z i : ℝ) ≤ (1 + η) * (i : ℝ) := by
  let τ := min η 1 / 4
  have hτ : 0 < τ := div_pos (lt_min hη zero_lt_one) (by norm_num)
  have hτ1 : τ ≤ 1 / 4 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
  have hτη : τ ≤ η / 4 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
  have hc : (1 + τ) * (1 + τ) ≤ 1 + η := by nlinarith only [hτη, mul_nonneg hτ.le (sub_nonneg.mpr hτ1)]
  obtain ⟨J, hJ⟩ := eventually_atTop.1 (hpnt.eventually (Iio_mem_nhds (show (1 : ℝ) < 1 + τ by linarith)))
  have hzInf : Tendsto z atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_logThreshold_atTop hsc)).congr
      (fun i => Real.exp_log (zero_lt_one.trans (hz.2.1 i)))
  have hs := ca_threshold_index_asymptotic_of_threshold_scales hz.2.1 hsc
  filter_upwards [hzInf.eventually_ge_atTop (primeAt J : ℝ), eventually_ge_atTop (1 : ℕ),
    hs.eventually (Iio_mem_nhds (show (1 : ℝ) < 1 + τ by linarith))] with i hi hi1 hsi
  rintro ⟨p, hp⟩
  have he := primeAt_caPrimeRank_eq_of_simpleFreshPrimeEdge ha hz hp
  have hz' := threshold_eq_prime_of_freshPrimeEdge ha hz hp.1
  have hJ' : J ≤ caPrimeRank z i := (Nat.nth_le_nth Nat.infinite_setOfPred_prime).mp (by
    change primeAt J ≤ primeAt (caPrimeRank z i)
    rw [he]
    exact_mod_cast (hi.trans_eq hz'))
  have hJi := hJ _ hJ'
  change ((caPrimeRank z i : ℕ) : ℝ) / ((primeAt (caPrimeRank z i) : ℝ) /
    Real.log (primeAt (caPrimeRank z i) : ℝ)) < 1 + τ at hJi
  rw [he, ← hz'] at hJi
  have hd : 0 < z i / Real.log (z i) := div_pos (zero_lt_one.trans (hz.2.1 i)) (Real.log_pos (hz.2.1 i))
  have hi0 : 0 < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
  have hsi' : z i / Real.log (z i) ≤ (1 + τ) * (i : ℝ) := (div_le_iff₀ hi0).mp hsi.le
  calc
    _ ≤ (1 + τ) * (z i / Real.log (z i)) := (div_le_iff₀ hd).mp hJi.le
    _ ≤ (1 + τ) * ((1 + τ) * (i : ℝ)) := mul_le_mul_of_nonneg_left hsi' (by positivity)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hc hi0.le

def thresholdGapBlock (z : ℕ → ℝ) (r i : ℕ) : Fin r → ℝ :=
  fun j => thresholdGaps z (i + j.val)

theorem thresholdGapBlock_eq_primeGapBlock_of_simplePrimeRun {a : ℕ → ℕ} {z : ℕ → ℝ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z) {r i : ℕ}
    (h : SimplePrimeRun a (r + 1) i) : thresholdGapBlock z r i = primeGapBlock r (caPrimeRank z i) := by
  have hprime := fun j : Fin (r + 1) => h j j.isLt
  choose p hp using hprime
  let q (j : ℕ) := if hj : j < r + 1 then p ⟨j, hj⟩ else 0
  have hq (j : ℕ) (hj : j < r + 1) : FreshPrimeEdge a (i + j) (q j) := by
    simpa only [q, dite_eq_left hj] using (hp ⟨j, hj⟩).1
  obtain ⟨b, hb, hgap⟩ := thresholdGaps_eq_normalizedPrimeGap_of_freshPrimeRun ha hz (Nat.succ_pos r) hq
  have hroot : caPrimeRank z i = b := by
    have he := hb 0 (Nat.succ_pos r)
    simp only [Nat.add_zero] at he
    rw [caPrimeRank, he, Nat.floor_natCast]
    exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime b
  rw [hroot]
  funext j
  exact hgap j.val (by have := j.isLt; omega)

theorem ca_thresholdGapBlock_weak_of_PG {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ} {B r : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hB : ClassicalCAMaxMultiplicityBound B) (hsc : CAThresholdScales a z γ)
    (hpnt : PrimeRankAsymptotic) (hPG : PrimeGapProductHypothesis) (hr : 0 < r) :
    Tendsto (empiricalProbability (thresholdGapBlock z r)) atTop (𝓝 (exponentialGapProduct r)) := by
  have hsub (i : ℕ) (hi : SimplePrimeRun a (r + 1) i) : ∃ p, SimpleFreshPrimeEdge a i p :=
    hi 0 (Nat.succ_pos r)
  have hmatch := prefixMatching_of_good_roots (a := thresholdGapBlock z r) (b := primeGapBlock r)
    (caPrimeRank z) (SimplePrimeRun a (r + 1))
    ((caPrimeRank_injOn_simpleFreshPrimeEdge ha hz).mono hsub)
    (simplePrimeRun_prefix_count ha hz hB hsc (r + 1))
    (fun η hη => (caPrimeRank_upper_of_primeRankAsymptotic ha hz hsc hpnt η hη).mono
      (fun i hi hgood => hi (hsub i hgood)))
    (fun ε hε => Eventually.of_forall fun i hi => by
      rw [thresholdGapBlock_eq_primeGapBlock_of_simplePrimeRun ha hz hi, dist_self]
      exact hε.le)
  exact empiricalProbability_tendsto_of_prefixMatching hmatch (hPG r hr)

end

end CAFrequency
