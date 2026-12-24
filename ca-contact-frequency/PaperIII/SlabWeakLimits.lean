import PaperIII.CriticalTransfer

open Filter MeasureTheory Set CAFrequency
open scoped BigOperators ENNReal Topology
namespace PaperIII
noncomputable section

private theorem empiricalProbability_toReal {Ω : Type*} [MeasurableSpace Ω]
    (a : ℕ → Ω) (N : ℕ) {S : Set Ω} (hS : MeasurableSet S) :
    ((empiricalProbability a N : Measure Ω) S).toReal =
      prefixMean (CAFrequency.indicator (fun i => a i ∈ S)) (N+1) := by
  classical
  change ((((N + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (N+1), Measure.dirac (a i)) S).toReal = _
  simp only [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_natCast, prefixMean]
  rw [ENNReal.toReal_sum (fun i _ => measure_ne_top _ _)]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by
    by_cases h : a i ∈ S <;> simp [Measure.dirac_apply' _ hS, CAFrequency.indicator, h]

/-- The weak-limit consequence of Lemma 5. The open test neighborhood
enlarges the gap box before applying Portmanteau. -/
theorem prime_gap_weak_limit_hyperplane_null (hslab : PrimeSlabAntiConcentration)
    {r : ℕ} (hr : 0 < r) {v : Fin r → ℝ} (hv : v ≠ 0) {K c : ℝ} (hK : 0 < K)
    {u : ℕ → ℕ} (hu : Tendsto u atTop atTop) {μ : ProbabilityMeasure (Fin r → ℝ)}
    (hμ : Tendsto (fun n => empiricalProbability (primeGapBlock r) (u n)) atTop (𝓝 μ)) :
    (μ : Measure (Fin r → ℝ)) {g | (∀ j, g j ≤ K) ∧ (∑ j, v j * g j) = c} = 0 := by
  classical
  let F (g : Fin r → ℝ) := ∑ j, v j * g j
  let H : Set (Fin r → ℝ) := {g | (∀ j, g j ≤ K) ∧ F g = c}
  have hF : Continuous F := continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_apply j))
  obtain ⟨C,hC,hCbound⟩ := hslab r hr (K+1) (by linarith) v hv
  have hbound {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
      (μ : Measure (Fin r → ℝ)) H ≤ ENNReal.ofReal (C * Real.sqrt η + η) := by
    let G : Set (Fin r → ℝ) := {g | (∀ j, g j < K+1) ∧ |F g-c| < η}
    have hG : IsOpen G := by
      have hbox : IsOpen (⋂ j : Fin r, {g : Fin r → ℝ | g j < K+1}) :=
        isOpen_iInter_of_finite (fun j => isOpen_lt (continuous_apply j) continuous_const)
      have hnear : IsOpen {g : Fin r → ℝ | |F g-c| < η} :=
        isOpen_lt (hF.sub continuous_const).abs continuous_const
      convert hbox.inter hnear using 1
      ext g
      simp [G]
    have hHG : H ⊆ G := by
      rintro g ⟨hb,he⟩
      refine ⟨fun j => (hb j).trans_lt (by linarith),?_⟩
      change |F g-c| < η
      rw [he,sub_self,abs_zero]
      exact hη
    refine (measure_mono hHG).trans ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ hG).trans ?_)
    apply liminf_le_of_frequently_le'
    have h := ((tendsto_add_atTop_nat 1).comp hu).eventually (hCbound c η hη hη1 η hη)
    refine (h.mono (fun n hn => ?_)).frequently
    have he := empiricalProbability_toReal (primeGapBlock r) (u n) hG.measurableSet
    have hfin : (empiricalProbability (primeGapBlock r) (u n) : Measure _) G ≠ ∞ := measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hfin, he]
    apply ENNReal.ofReal_le_ofReal
    refine (prefixMean_mono (fun i => ?_) (u n+1)).trans hn
    by_cases hi : primeGapBlock r i ∈ G
    · have htest : (∀ j, primeGapBlock r i j ≤ K+1) ∧
          |(∑ j, v j * primeGapBlock r i j)-c| ≤ η := ⟨fun j => (hi.1 j).le, hi.2.le⟩
      simp [CAFrequency.indicator, hi, htest]
    · have hnonneg := indicator_nonneg (fun j => (∀ h, primeGapBlock r j h ≤ K+1) ∧
        |(∑ h, v h * primeGapBlock r j h)-c| ≤ η) i
      simpa only [CAFrequency.indicator, hi, ite_false] using hnonneg
  let η (n : ℕ) := ((n+1 : ℕ) : ℝ)⁻¹
  have hη : Tendsto η atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have ht := ((Real.continuous_sqrt.continuousAt.tendsto.comp hη).const_mul C).add hη
  simp only [Real.sqrt_zero, mul_zero, add_zero] at ht
  have ht' := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht
  rw [ENNReal.ofReal_zero] at ht'
  have heta (n : ℕ) : 0 < η n ∧ η n ≤ 1 := by
    refine ⟨inv_pos.mpr (by positivity), inv_le_one_of_one_le₀ ?_⟩
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hzero := ge_of_tendsto ht' (Eventually.of_forall fun n => hbound (heta n).1 (heta n).2)
  exact le_antisymm hzero bot_le

end
end PaperIII
