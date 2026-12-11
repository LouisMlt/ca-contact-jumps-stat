import CAFrequency.CACleanWindowGeometry
import CAFrequency.FiniteMarginStatistics
import Mathlib.MeasureTheory.Measure.Continuity

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology Classical

namespace CAFrequency

noncomputable section

theorem empiricalProbability_measureReal_eq_count {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (x : ℕ → Ω) (N : ℕ) {S : Set Ω} (hS : MeasurableSet S) :
    (empiricalProbability x N : Measure Ω).real S =
      (((Finset.range (N + 1)).filter (fun i => x i ∈ S)).card : ℝ) / (N + 1 : ℝ) := by
  classical
  rw [measureReal_empiricalProbability _ _ hS, prefixMean, div_eq_mul_inv, mul_comm, Nat.cast_succ]
  simp only [indicator, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

private def upperGapTail {r : ℕ} (K : ℕ) : Set (Fin r → ℝ) :=
  ⋃ j : Fin r, (fun v => v j) ⁻¹' Ici (K : ℝ)

private theorem isClosed_upperGapTail {r : ℕ} (K : ℕ) : IsClosed (upperGapTail (r := r) K) :=
  isClosed_iUnion_of_finite (fun j => isClosed_Ici.preimage (continuous_apply j))

private theorem upperGapTail_antitone (r : ℕ) : Antitone (upperGapTail (r := r)) := by
  intro K L hKL v hv
  obtain ⟨j, hj⟩ := mem_iUnion.mp hv
  exact mem_iUnion.mpr ⟨j, (show (K : ℝ) ≤ L by exact_mod_cast hKL).trans hj⟩

private theorem iInter_upperGapTail_eq_empty (r : ℕ) : (⋂ K, upperGapTail (r := r) K) = ∅ := by
  ext v
  constructor
  · intro hv
    let M := (Finset.univ : Finset (Fin r)).sup (fun j => ⌈v j⌉₊)
    obtain ⟨j, hj⟩ := mem_iUnion.mp (mem_iInter.mp hv (M + 1))
    have hle : v j ≤ M := (Nat.le_ceil _).trans (by
      exact_mod_cast (Finset.le_sup (f := fun j => ⌈v j⌉₊) (Finset.mem_univ j)))
    change ((M + 1 : ℕ) : ℝ) ≤ v j at hj
    push_cast at hj
    linarith
  · simp

private theorem eventually_count_upperGapTail {r : ℕ} {x : ℕ → Fin r → ℝ}
    {μ : ProbabilityMeasure (Fin r → ℝ)} (h : Tendsto (empiricalProbability x) atTop (𝓝 μ))
    (ε : ℝ) (hε : 0 < ε) : ∃ K : ℕ, ∀ᶠ N : ℕ in atTop,
      (((Finset.range (N + 1)).filter (fun i => x i ∈ upperGapTail K)).card : ℝ) ≤ ε * (N + 1 : ℝ) := by
  classical
  have hlim := tendsto_measure_iInter_atTop (μ := (μ : Measure (Fin r → ℝ)))
    (fun K => (isClosed_upperGapTail K).measurableSet.nullMeasurableSet)
    (upperGapTail_antitone r) ⟨0, measure_ne_top _ _⟩
  rw [iInter_upperGapTail_eq_empty, measure_empty] at hlim
  obtain ⟨K, hK⟩ := (hlim.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists
  refine ⟨K, ?_⟩
  have hupper := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h (isClosed_upperGapTail K)
  have hbound := eventually_lt_of_limsup_lt (hupper.trans_lt hK)
  filter_upwards [hbound] with N hN
  have hR := (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hN.le
  rw [← measureReal_def, ENNReal.toReal_ofReal hε.le,
    empiricalProbability_measureReal_eq_count _ _ (isClosed_upperGapTail K).measurableSet] at hR
  exact (div_le_iff₀ (by positivity)).mp hR

/- The window start is the observation index. Joint applications can use
several subwindows of the same threshold-gap block. -/
theorem ca_local_margin_weak_of_PG {a : ℕ → ℕ} {z : ℕ → ℝ} {γ α : ℝ} {k B : ℕ}
    (R : ℕ) (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hB : ClassicalCAMaxMultiplicityBound B) (hsc : CAThresholdScales a z γ)
    (hpnt : PrimeRankAsymptotic) (hPG : PrimeGapProductHypothesis) (hk : 0 < k) (hα : 0 < α) :
    Tendsto (empiricalProbability (fun i => localSignedSupportingMargin (caX α a) (caY k a) R
      (i + (R + 1)))) atTop
      (𝓝 ((exponentialGapProduct (localGapCount R)).map (unitWidthWindowMargin (1 - α) R))) := by
  classical
  let r := localGapCount R
  let x := thresholdGapBlock z r
  let U := unitWidthWindowMargin (1 - α) R
  have hx := ca_thresholdGapBlock_weak_of_PG ha hz hB hsc hpnt hPG
    (show 0 < r by unfold r localGapCount; omega)
  have hb : Tendsto (empiricalProbability (U ∘ x)) atTop
      (𝓝 ((exponentialGapProduct r).map U)) := by
    have hc := continuous_unitWidthWindowMargin (1 - α) R
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hx hc
    simpa only [empiricalProbability_map _ _ hc.measurable] using h
  apply empiricalProbability_tendsto_of_prefixMatching _ hb
  intro ε hε
  let η := ε / 4
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨K, hK⟩ := eventually_count_upperGapTail hx η hη
  obtain ⟨A, hA⟩ := eventually_atTop.1 (ca_clean_window_margin_uniform (K := K) R ha hz hsc hk hα ε hε)
  have hcut : Tendsto (fun n : ℕ => n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  have hlarge := (Tendsto.const_mul_atTop hη (tendsto_natCast_atTop_atTop.comp hcut)).eventually_ge_atTop (A : ℝ)
  filter_upwards [hcut.eventually (simplePrimeRun_prefix_count ha hz hB hsc (2 * (R + 1)) η hη),
    hK, hlarge] with N hN hkN hAN
  obtain ⟨G, hG, hgood, hcard⟩ := hN
  let T := Finset.range (N + 1)
  let F := T.filter (fun i => x i ∈ upperGapTail K)
  let H := G \ (F ∪ Finset.range A)
  have hH : H ⊆ T := Finset.sdiff_subset.trans hG
  refine ⟨H, id, hH, by simpa using hH, Set.injOn_id _, ?_, ?_⟩
  · have hsmall : (T \ H).card ≤ (T \ G).card + F.card + A := by
      rw [show T \ H = (T \ G) ∪ (T ∩ (F ∪ Finset.range A)) by
        ext i; simp [H]; tauto]
      refine (Finset.card_union_le _ _).trans ?_
      have h := (Finset.card_le_card (Finset.inter_subset_right (s₁ := T) (s₂ := F ∪ Finset.range A))).trans
        (Finset.card_union_le F (Finset.range A))
      rw [Finset.card_range] at h
      omega
    rw [Finset.card_sdiff_of_subset hH, Finset.card_sdiff_of_subset hG] at hsmall
    have hsmallR : ((T.card - H.card : ℕ) : ℝ) ≤ ((T.card - G.card : ℕ) : ℝ) + F.card + A := by
      exact_mod_cast hsmall
    rw [Nat.cast_sub (Finset.card_le_card hH), Nat.cast_sub (Finset.card_le_card hG)] at hsmallR
    simp only [T, Finset.card_range, Nat.cast_succ] at hsmallR hcard
    change (F.card : ℝ) ≤ η * (N + 1 : ℝ) at hkN
    change (A : ℝ) ≤ η * ((N + 1 : ℕ) : ℝ) at hAN
    rw [Nat.cast_succ] at hAN
    dsimp [η] at hsmallR hcard hkN hAN
    linarith only [hsmallR, hcard, hkN, hAN, mul_nonneg hε.le (show 0 ≤ (N + 1 : ℝ) by positivity)]
  · intro i hi
    obtain ⟨hiG, hiF⟩ := Finset.mem_sdiff.mp hi
    have hiA : A ≤ i := le_of_not_gt fun h => hiF (Finset.mem_union_right _ (Finset.mem_range.mpr h))
    have hiT := hH hi
    have hiK : ∀ j : Fin r, x i j ≤ K := by
      intro j
      by_contra! h
      exact hiF (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiT, mem_iUnion.mpr ⟨j, h.le⟩⟩))
    simpa only [Real.dist_eq, id_eq, Function.comp_apply] using hA i hiA (hgood i hiG) hiK

end

end CAFrequency
