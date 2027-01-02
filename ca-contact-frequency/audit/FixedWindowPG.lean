module

public import CAFrequency.EmpiricalTransfer
public import CAFrequency.CACleanWindowGeometry
public import CAFrequency.CALocalMarginLaw
public import CAFrequency.CAWindowDomination
public import CAFrequency.GlobalContactPatterns
public import CAFrequency.CAFaceWords
public import CAFrequency.CAFaceDiscrepancy
public import BorelRenewal.LocalBlocks
public import BorelRenewal.Stationary

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace CAFrequency

noncomputable section

def modelMarginLaw {ι : Type*} (δ : ℝ) (Q : ℕ) (root : ι → ℤ) :
    ProbabilityMeasure (ι → ℝ) :=
  BorelRenewal.bilateralExp.toProbabilityMeasure.map
    (fun E i => BorelRenewal.localSignedMargin δ Q (root i) E)

/-- PG gives the joint law of model margins computed from the prime-gap
blocks. The entire finite collection of roots uses the same block. -/
theorem primeGap_modelMargins_of_PG (hPG : PrimeGapProductHypothesis)
    {ι : Type*} [Fintype ι] (δ : ℝ) (Q : ℕ) (lo : ℤ) {r : ℕ} (hr : 0 < r)
    (root : ι → ℤ) (hleft : ∀ i, lo ≤ root i - (Q : ℤ) + 1)
    (hright : ∀ i, root i + (Q : ℤ) + 1 < lo + (r : ℤ)) :
    Tendsto (empiricalProbability
      (BorelRenewal.gapBlockSignedMargins δ Q lo r root ∘ primeGapBlock r)) atTop
      (𝓝 (modelMarginLaw δ Q root)) := by
  have h := primeGapBlock_continuous_statistics_of_PG hPG hr
    (BorelRenewal.continuous_gapBlockSignedMargins δ Q lo r root)
  have hLaw : (exponentialGapProduct r).map (BorelRenewal.gapBlockSignedMargins δ Q lo r root) =
      modelMarginLaw δ Q root := by
    apply ProbabilityMeasure.toMeasure_injective
    exact BorelRenewal.measure_map_gapBlockSignedMargins δ Q lo r root hleft hright
  rw [hLaw] at h
  exact h

theorem margin_coordinate_level_null {ι : Type*} {δ t : ℝ} (hδ : 0 ≤ δ) (ht : 0 ≤ t)
    (Q : ℕ) (root : ι → ℤ) (i : ι) :
    (modelMarginLaw δ Q root : Measure (ι → ℝ)) {v | v i = t} = 0 := by
  have hm : Measurable (fun (E : BorelRenewal.ExpSample) j =>
      BorelRenewal.localSignedMargin δ Q (root j) E) :=
    measurable_pi_iff.mpr (fun j => BorelRenewal.measurable_localSignedMargin ..)
  change (modelMarginLaw δ Q root : Measure (ι → ℝ)) ((fun v => v i) ⁻¹' ({t} : Set ℝ)) = 0
  rw [modelMarginLaw, ProbabilityMeasure.map_apply' _ hm.aemeasurable
    ((measurable_pi_apply i) (measurableSet_singleton t))]
  exact BorelRenewal.localSignedMargin_nonnegative_level_null hδ ht Q (root i)

private theorem walkPath_sub_sum (δ : ℝ) (g : ℕ → ℝ) (u m : ℕ) :
    BorelRenewal.walkPath δ g (u + m) - BorelRenewal.walkPath δ g u =
      ∑ j ∈ Finset.range m, BorelRenewal.walkSlope δ g (u + j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← Nat.add_assoc, BorelRenewal.walkPath_succ, ← ih]
    ring

private theorem inf'_add_left_real {ι : Type*} (F : Finset ι) (hF : F.Nonempty)
    (s : ℝ) (f : ι → ℝ) : F.inf' hF (fun j => s + f j) = s + F.inf' hF f := by
  apply le_antisymm
  · obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_inf' hF f
    rw [he]
    exact Finset.inf'_le (fun j => s + f j) hj
  · exact Finset.le_inf' _ _ (fun j hj => add_le_add_right (Finset.inf'_le f hj) _)

private theorem sup'_add_left_real {ι : Type*} (F : Finset ι) (hF : F.Nonempty)
    (s : ℝ) (f : ι → ℝ) : F.sup' hF (fun j => s + f j) = s + F.sup' hF f := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ (fun j hj => add_le_add_right (Finset.le_sup' f hj) _)
  · obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_sup' hF f
    rw [he]
    exact Finset.le_sup' (fun j => s + f j) hj

set_option maxHeartbeats 400000 in
theorem unitWidthWindowMargin_eq_integrated_walk (δ : ℝ) (R : ℕ)
    (g : Fin (localGapCount R) → ℝ) :
    unitWidthWindowMargin δ R g =
      BorelRenewal.localSignedMargin δ R (R + 1 : ℤ) (BorelRenewal.extendGapBlock 2 g) := by
  let E := BorelRenewal.extendGapBlock 2 g
  let D := BorelRenewal.rightIncrements E 0
  let Z := BorelRenewal.bilateralPath δ E
  let S := δ - E 1
  let A (j : ℕ) := ∑ d ∈ Finset.range j, (δ - if hd : d < localGapCount R then g ⟨d, hd⟩ else 0)
  have hD (j : ℕ) : D j = if hj : j < localGapCount R then g ⟨j, hj⟩ else 0 := by
    have h : (0 : ℤ) + 2 + (j : ℤ) - 2 = (j : ℤ) := by omega
    simp only [D, BorelRenewal.rightIncrements, E, BorelRenewal.extendGapBlock, h, Int.toNat_natCast]
    by_cases hj : j < localGapCount R
    · rw [dite_eq_left hj, dite_eq_left (show 2 ≤ (0 : ℤ) + 2 + (j : ℤ) ∧
        (0 : ℤ) + 2 + (j : ℤ) < 2 + (localGapCount R : ℤ) by omega)]
    · rw [dite_eq_right hj, dite_eq_right (show ¬ (2 ≤ (0 : ℤ) + 2 + (j : ℤ) ∧
        (0 : ℤ) + 2 + (j : ℤ) < 2 + (localGapCount R : ℤ)) by omega)]
  have hA (j : ℕ) : BorelRenewal.walkSlope δ D j = A j := by
    induction j with
    | zero => simp [A, BorelRenewal.walkSlope]
    | succ j ih =>
      rw [BorelRenewal.walkSlope_succ, ih, hD]
      dsimp only [A]
      rw [Finset.sum_range_succ]
      ring
  have hZ (j : ℕ) : Z (j : ℤ) = (j : ℝ) * S + BorelRenewal.walkPath δ D j := rfl
  have hC (u m : ℕ) (hm : 0 < m) : BorelRenewal.secant Z (u : ℤ) ((u + m : ℕ) : ℤ) =
      S + (∑ j ∈ Finset.range m, A (u + j)) / (m : ℝ) := by
    unfold BorelRenewal.secant
    rw [hZ, hZ]
    simp only [Int.cast_natCast, Int.cast_add, Nat.cast_add, add_sub_cancel_left]
    rw [show ((u : ℝ) + m) * S + BorelRenewal.walkPath δ D (u + m) -
      ((u : ℝ) * S + BorelRenewal.walkPath δ D u) = (m : ℝ) * S +
      (BorelRenewal.walkPath δ D (u + m) - BorelRenewal.walkPath δ D u) by ring]
    rw [walkPath_sub_sum, div_eq_iff (by exact_mod_cast hm.ne'), add_mul, div_mul_cancel₀ _ (by exact_mod_cast hm.ne')]
    simp only [hA, mul_comm (m : ℝ)]
  let L (j : Fin (R + 1)) := (∑ d ∈ Finset.range (R + 1 - j.val), A (j.val + d)) / (R + 1 - j.val : ℕ)
  let V (j : Fin (R + 1)) := (∑ d ∈ Finset.range (j.val + 1), A (R + 1 + d)) / (j.val + 1 : ℕ)
  have hleft (j : Fin (R + 1)) : BorelRenewal.secant Z (R + 1 : ℤ) (R + 1 - ((j.val + 1 : ℕ) : ℤ)) =
      S + L j.rev := by
    have hj := j.isLt
    have hj' : j.rev.val + (R + 1 - j.rev.val) = R + 1 := by have := j.rev.isLt; omega
    have hleft' : (R + 1 : ℤ) - ((j.val + 1 : ℕ) : ℤ) = (j.rev.val : ℤ) := by
      simp only [Fin.val_rev]; omega
    have hc := hC j.rev.val (R + 1 - j.rev.val) (by have := j.rev.isLt; omega)
    rw [hj'] at hc
    rw [hleft', ← hc]
    simp only [Nat.cast_add, Nat.cast_one, BorelRenewal.secant]
    have hd : ((j.rev.val : ℤ) : ℝ) - ((R + 1 : ℤ) : ℝ) =
        -(((R + 1 : ℤ) : ℝ) - ((j.rev.val : ℤ) : ℝ)) := by ring
    rw [← neg_sub (Z _), hd, neg_div_neg_eq]
  have hright (j : Fin (R + 1)) : BorelRenewal.secant Z (R + 1 : ℤ) (R + 1 + ((j.val + 1 : ℕ) : ℤ)) =
      S + V j := by
    simpa only [V, Nat.cast_add, Nat.cast_one] using hC (R + 1) (j.val + 1) (Nat.succ_pos _)
  have hrev : Finset.univ.inf' (Finset.univ_nonempty (α := Fin (R + 1))) (fun j => L j.rev) =
      Finset.univ.inf' Finset.univ_nonempty L := by
    apply le_antisymm <;> apply Finset.le_inf' <;> intro i hi
    · simpa only [Fin.rev_rev] using
        Finset.inf'_le (fun j => L j.rev) (Finset.mem_univ i.rev)
    · exact Finset.inf'_le L (Finset.mem_univ i.rev)
  rw [BorelRenewal.localSignedMargin_eq_secants]
  change Finset.univ.inf' Finset.univ_nonempty L - Finset.univ.sup' Finset.univ_nonempty V =
    BorelRenewal.localLeftSecantInf Z R (R + 1) - BorelRenewal.localRightSecantSup Z R (R + 1)
  simp only [BorelRenewal.localLeftSecantInf, BorelRenewal.localRightSecantSup, hleft, hright]
  rw [inf'_add_left_real, sup'_add_left_real, hrev]
  abel

def modelSignedMarginLaw (δ : ℝ) (R : ℕ) (c : ℤ) : ProbabilityMeasure ℝ :=
  BorelRenewal.bilateralExp.toProbabilityMeasure.map (BorelRenewal.localSignedMargin δ R c)

theorem unitWidthWindowMargin_map_eq_modelSignedMarginLaw (δ : ℝ) (R : ℕ) :
    (exponentialGapProduct (localGapCount R)).map (unitWidthWindowMargin δ R) =
      modelSignedMarginLaw δ R (R + 1) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, modelSignedMarginLaw, ProbabilityMeasure.toMeasure_map]
  have hr := BorelRenewal.readGapBlock_measurePreserving 2 (localGapCount R)
  change Measure.map (unitWidthWindowMargin δ R) (BorelRenewal.iidExp (localGapCount R)) = _
  rw [← hr.map_eq, Measure.map_map (continuous_unitWidthWindowMargin δ R).measurable hr.measurable]
  congr 1
  funext E
  rw [Function.comp_apply, unitWidthWindowMargin_eq_integrated_walk]
  apply BorelRenewal.localSignedMargin_extend_readGapBlock
  · omega
  · unfold localGapCount; omega

theorem modelSignedMarginLaw_apply {δ : ℝ} {R : ℕ} {c : ℤ} {S : Set ℝ} (hS : MeasurableSet S) :
    (modelSignedMarginLaw δ R c : Measure ℝ) S =
      BorelRenewal.bilateralExp (BorelRenewal.localSignedMargin δ R c ⁻¹' S) := by
  rw [modelSignedMarginLaw, ProbabilityMeasure.map_apply' _
    (BorelRenewal.measurable_localSignedMargin ..).aemeasurable hS]
  rfl

private theorem exp_one_nonnegative : ∀ᵐ x ∂expMeasure 1, 0 ≤ x := by
  rw [ae_iff]
  rw [show {x : ℝ | ¬ 0 ≤ x} = Iio 0 by ext x; exact not_le]
  rw [BorelRenewal.expMeasure_one_eq_withDensity, withDensity_apply _ measurableSet_Iio,
    lintegral_exponentialPDF_of_nonpos le_rfl]

private theorem lintegral_exp_neg_Ioi : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) = 1 := by
  have h (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      ENNReal.ofReal (Real.exp (-t)) = exponentialPDF 1 t := by
    rw [exponentialPDF_of_nonneg (show 0 ≤ t from ht.le)]
    simp
  rw [setLIntegral_congr_fun measurableSet_Ioi h]
  have he := BorelRenewal.expMeasure_one_Ioi (x := 0) le_rfl
  rw [BorelRenewal.expMeasure_one_eq_withDensity, withDensity_apply _ measurableSet_Ioi] at he
  simpa using he

private theorem exp_one_integrable_mean : Integrable id (expMeasure 1) ∧
    (∫ x, x ∂expMeasure 1) = 1 := by
  have hnn : ∀ᵐ x ∂expMeasure 1, 0 ≤ x := exp_one_nonnegative
  have hm : AEStronglyMeasurable (fun x : ℝ => x) (expMeasure 1) := measurable_id.aestronglyMeasurable
  have h : ∫⁻ x, ENNReal.ofReal x ∂expMeasure 1 = 1 := by
    rw [lintegral_eq_lintegral_meas_lt (expMeasure 1) hnn hm.aemeasurable]
    change (∫⁻ t in Ioi (0 : ℝ), expMeasure 1 (Ioi t)) = 1
    rw [setLIntegral_congr_fun measurableSet_Ioi (fun t ht => BorelRenewal.expMeasure_one_Ioi ht.le)]
    exact lintegral_exp_neg_Ioi
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable hm hnn).mp ?_, ?_⟩
  · rw [h]
    exact ENNReal.one_ne_top
  · rw [integral_eq_lintegral_of_nonneg_ae hnn hm, h, ENNReal.toReal_one]

def expOne : ProbabilityMeasure ℝ := by
  letI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  exact (expMeasure 1).toProbabilityMeasure

private theorem ca_thresholdGaps_weak_of_PG {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ} {B : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hB : ClassicalCAMaxMultiplicityBound B) (hsc : CAThresholdScales a z γ)
    (hpnt : PrimeRankAsymptotic) (hPG : PrimeGapProductHypothesis) :
    Tendsto (empiricalProbability (thresholdGaps z)) atTop (𝓝 expOne) := by
  have hx := ca_thresholdGapBlock_weak_of_PG ha hz hB hsc hpnt hPG (r := 1) Nat.one_pos
  have hv := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hx
    (continuous_apply (A := fun _ : Fin 1 => ℝ) 0)
  rw [show (exponentialGapProduct 1).map (fun v => v 0) = expOne by
    apply ProbabilityMeasure.toMeasure_injective
    rw [ProbabilityMeasure.toMeasure_map]
    change Measure.map (fun v : Fin 1 → ℝ => v 0) (Measure.pi (fun _ : Fin 1 => expMeasure 1)) = expMeasure 1
    letI : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
    simpa only [measure_univ, Finset.prod_const_one, one_smul] using
      Measure.pi_map_eval (fun _ : Fin 1 => expMeasure 1) 0] at hv
  change Tendsto (fun n => (empiricalProbability (thresholdGapBlock z 1) n).map
    (fun p : Fin 1 → ℝ => p 0)) atTop (𝓝 expOne) at hv
  simp_rw [empiricalProbability_map _ _ (measurable_pi_apply (0 : Fin 1))] at hv
  exact hv

private theorem positiveMargin_integrable_mean (δ : ℝ) (hδ : 0 ≤ δ) (R : ℕ) (c : ℤ) :
    Integrable (BorelRenewal.localPositiveMargin δ R c) BorelRenewal.bilateralExp ∧
      (∫ E, BorelRenewal.localPositiveMargin δ R c E ∂BorelRenewal.bilateralExp) =
        (BorelRenewal.windowBase δ R).toReal := by
  have hl := BorelRenewal.localSignedMargin_positive_mean hδ R c
  have hn : 0 ≤ᵐ[BorelRenewal.bilateralExp] BorelRenewal.localPositiveMargin δ R c :=
    Eventually.of_forall fun _ => le_max_right _ _
  have hm : AEStronglyMeasurable (BorelRenewal.localPositiveMargin δ R c) BorelRenewal.bilateralExp :=
    (BorelRenewal.measurable_localPositiveMargin δ R c).aestronglyMeasurable
  have hfin : BorelRenewal.windowBase δ R ≠ ∞ := by
    have ht := BorelRenewal.localSignedMargin_tail hδ (t := 0) le_rfl R c
    simp only [neg_zero, Real.exp_zero, ENNReal.ofReal_one, mul_one] at ht
    rw [← ht]
    exact measure_ne_top _ _
  exact ⟨(lintegral_ofReal_ne_top_iff_integrable hm hn).mp (hl.trans_ne hfin),
    by rw [integral_eq_lintegral_of_nonneg_ae hn hm, hl]⟩

theorem ca_signed_margin_weak_of_PG {a : ℕ → ℕ} {z : ℕ → ℝ} {γ α : ℝ} {k B : ℕ}
    (R : ℕ) (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hB : ClassicalCAMaxMultiplicityBound B) (hsc : CAThresholdScales a z γ)
    (hpnt : PrimeRankAsymptotic) (hPG : PrimeGapProductHypothesis) (hk : 0 < k) (hα : 0 < α) :
    Tendsto (empiricalProbability (fun i => localSignedSupportingMargin (caX α a) (caY k a) R
      (i + 1))) atTop (𝓝 (modelSignedMarginLaw (1 - α) R (R + 1))) := by
  have h := ca_local_margin_weak_of_PG R ha hz hB hsc hpnt hPG hk hα
  rw [unitWidthWindowMargin_map_eq_modelSignedMarginLaw] at h
  apply (empiricalProbability_tendsto_iff_shift (fun i =>
    localSignedSupportingMargin (caX α a) (caY k a) R (i + 1)) R).mpr
  simpa only [add_assoc, add_comm R 1] using h

theorem ca_local_margin_mean_of_PG {a : ℕ → ℕ} {z : ℕ → ℝ} {γ α : ℝ} {k B : ℕ}
    (R : ℕ) (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hB : ClassicalCAMaxMultiplicityBound B) (hsc : CAThresholdScales a z γ)
    (hpnt : PrimeRankAsymptotic) (hPG : PrimeGapProductHypothesis) (hk : 0 < k)
    (hα : 0 < α) (hα' : α < 1) :
    Tendsto (prefixMean (fun i => max (localSignedSupportingMargin (caX α a) (caY k a) R (i + 1)) 0))
      atTop (𝓝 (BorelRenewal.windowBase (1 - α) R).toReal) := by
  let f (i : ℕ) := localSignedSupportingMargin (caX α a) (caY k a) R (i + 1)
  let g (i : ℕ) := 2 * thresholdGaps z i
  let δ := 1 - α
  let c : ℤ := R + 1
  let ψ (x : ℝ) := max x 0
  let χ (x : ℝ) := 2 * x
  let μ := (modelSignedMarginLaw δ R c).map ψ
  let ν := expOne.map χ
  have hψ : Continuous ψ := continuous_id.max continuous_const
  have hχ : Continuous χ := continuous_id.const_mul 2
  have hf : Tendsto (empiricalProbability (ψ ∘ f)) atTop (𝓝 μ) := by
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
      (ca_signed_margin_weak_of_PG R ha hz hB hsc hpnt hPG hk hα) hψ
    simpa only [empiricalProbability_map _ _ hψ.measurable] using h
  have hg : Tendsto (empiricalProbability g) atTop (𝓝 ν) := by
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _
      (ca_thresholdGaps_weak_of_PG ha hz hB hsc hpnt hPG) hχ
    simpa only [empiricalProbability_map _ _ hχ.measurable, χ, Function.comp_def] using h
  have hμ : (μ : Measure ℝ) = Measure.map (BorelRenewal.localPositiveMargin δ R c) BorelRenewal.bilateralExp := by
    simp only [μ, modelSignedMarginLaw, ProbabilityMeasure.toMeasure_map]
    exact Measure.map_map hψ.measurable (BorelRenewal.measurable_localSignedMargin ..)
  have hν : (ν : Measure ℝ) = Measure.map χ (expMeasure 1) := ProbabilityMeasure.toMeasure_map expOne
  have hm := BorelRenewal.measurable_localPositiveMargin δ R c
  have hpos := positiveMargin_integrable_mean δ (sub_nonneg.mpr hα'.le) R c
  have hμn : ∀ᵐ x ∂(μ : Measure ℝ), 0 ≤ x := by
    rw [hμ, ae_map_iff hm.aemeasurable (measurableSet_Ici (a := (0 : ℝ)))]
    exact Eventually.of_forall fun _ => le_max_right _ _
  have hνn : ∀ᵐ x ∂(ν : Measure ℝ), 0 ≤ x := by
    rw [hν, ae_map_iff hχ.measurable.aemeasurable (measurableSet_Ici (a := (0 : ℝ)))]
    exact exp_one_nonnegative.mono fun _ h => mul_nonneg (by norm_num) h
  have hμi : Integrable id (μ : Measure ℝ) := by
    rw [hμ, integrable_map_measure measurable_id.aestronglyMeasurable hm.aemeasurable]
    exact hpos.1
  have hνi : Integrable id (ν : Measure ℝ) := by
    rw [hν, integrable_map_measure measurable_id.aestronglyMeasurable hχ.measurable.aemeasurable]
    exact exp_one_integrable_mean.1.const_mul 2
  have hmean : (∫ x, x ∂(ν : Measure ℝ)) = 2 := by
    rw [hν, integral_map hχ.measurable.aemeasurable
      (show AEStronglyMeasurable (fun x : ℝ => x) _ from measurable_id.aestronglyMeasurable)]
    change (∫ x, 2 * x ∂expMeasure 1) = 2
    rw [integral_const_mul, exp_one_integrable_mean.2, mul_one]
  have hgm : Tendsto (prefixMean g) atTop (𝓝 (∫ x, x ∂(ν : Measure ℝ))) := by
    rw [hmean]
    have h := (ca_threshold_gap_empirical_mean_of_threshold_scales hz hsc).const_mul 2
    rw [mul_one] at h
    exact h.congr (fun N => by simp only [g, prefixMean, Finset.mul_sum]; ring)
  have hd : ∀ᶠ i in atTop, (ψ ∘ f) i ≤ g i :=
    (ca_positive_local_margin_eventually_dominated ha hz hsc hk hα hα'.le (by norm_num : (0 : ℝ) < 1)).mono
      (fun i hi => by simpa only [ψ, f, g, Function.comp_apply, one_add_one_eq_two] using hi R)
  have hlim := prefixMean_of_weak_empirical_limit_of_dominated hf hg
    (fun _ => le_max_right _ _) (fun i => mul_nonneg (by norm_num) (thresholdGaps_nonneg hz.1 hz.2.1 i))
    hd hμn hνn hμi hνi hgm
  rw [hμ, integral_map hm.aemeasurable
    (show AEStronglyMeasurable (fun x : ℝ => x) _ from measurable_id.aestronglyMeasurable)] at hlim
  change Tendsto _ atTop (𝓝 (∫ E, BorelRenewal.localPositiveMargin δ R c E ∂BorelRenewal.bilateralExp)) at hlim
  rw [hpos.2] at hlim
  exact hlim

private theorem modelSignedMarginLaw_level_null {δ t : ℝ} (hδ : 0 ≤ δ) (ht : 0 ≤ t)
    (R : ℕ) (c : ℤ) : (modelSignedMarginLaw δ R c : Measure ℝ) {t} = 0 := by
  rw [modelSignedMarginLaw_apply (measurableSet_singleton t)]
  exact BorelRenewal.localSignedMargin_nonnegative_level_null hδ ht R c

private theorem model_margin_small_band_bound_of_weak {δ : ℝ} (hδ : 0 ≤ δ) (R : ℕ) (c : ℤ)
    {s : ℕ → ℝ} (hl : Tendsto (empiricalProbability s) atTop (𝓝 (modelSignedMarginLaw δ R c)))
    (η : ℝ) (hη : 0 < η) (e : ℝ) (he : 0 < e) :
    ∀ᶠ N in atTop, prefixMean (indicator (fun i => 0 ≤ s i ∧ s i ≤ η)) N ≤ η + e := by
  have h := signedMarginBand_frequency_of_weak_empirical_limit hl hη.le
    (modelSignedMarginLaw_level_null hδ le_rfl R _) (modelSignedMarginLaw_level_null hδ hη.le R _)
  have hle : (modelSignedMarginLaw δ R c : Measure ℝ).real (Icc 0 η) ≤ η := by
    rw [measureReal_def, modelSignedMarginLaw_apply measurableSet_Icc]
    change (BorelRenewal.bilateralExp
      {E | 0 ≤ BorelRenewal.localSignedMargin δ R c E ∧
        BorelRenewal.localSignedMargin δ R c E ≤ η}).toReal ≤ η
    have hb := BorelRenewal.localSignedMargin_small_band_le hδ hη.le R c
    have h := (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hb
    simpa only [ENNReal.toReal_ofReal hη.le] using h
  exact (h.eventually (Iio_mem_nhds (show _ < η + e by linarith))).mono (fun _ hn => hn.le)

/-- Conditional contact density for the complete numerical CA tail. All
local statistics are derived from PG and the stated classical inputs. -/
theorem ca_contact_density_of_PG {a c : ℕ → ℕ} {z : ℕ → ℝ} {γ α : ℝ} {k B : ℕ}
    (ha : CATailEnumeration a) (hc : CAContactIndices k α a c)
    (hz : SharedThresholdCoordinates a z) (hB : ClassicalCAMaxMultiplicityBound B)
    (hsc : CAThresholdScales a z γ) (hpnt : PrimeRankAsymptotic) (hPG : PrimeGapProductHypothesis)
    (hk : 0 < k) (hα : 0 < α) (hα' : α < 1) :
    Tendsto (prefixMean (indicator (fun i => FixedLevelFaithful.Contact k α (a (i + 1))))) atTop (𝓝 α) := by
  let δ := 1 - α
  let p (i : ℕ) := FixedLevelFaithful.Contact k α (a (i + 1))
  let s (R i : ℕ) := localSignedSupportingMargin (caX α a) (caY k a) R (i + 1)
  let g (i : ℕ) := supportingMargin (caX α a) (caY k a) (i + 1)
  let d (R : ℕ) := (BorelRenewal.windowBase δ R).toReal
  have hδ : 0 < δ := sub_pos.mpr hα'
  have hδ' : δ < 1 := sub_lt_self _ hα
  have hx := caX_strictMono ha hα
  have hy := caY_strictMono ha hk
  have hb (i : ℕ) : BddAbove (secant (caX α a) (caY k a) (i + 1) '' Ioi (i + 1)) :=
    rightSecants_bddAbove_of_contact hx (ca_adjacentContacts ha hc 0).2.1 (i + 1)
  have ht (i : ℕ) : IsContact (caX α a) (caY k a) (i + 1) ↔ p i :=
    support_contact_equivalence ha (Nat.succ_pos i)
  have hflag (R i : ℕ) (hi : p i) : 0 ≤ s R i :=
    localSignedSupportingMargin_nonneg_of_contact hx hy R i ((ht i).mpr hi)
  have hdom (R i : ℕ) : g i ≤ max (s R i) 0 := supportingMargin_le_local hx hy R i (hb i)
  have hzero (i : ℕ) (hi : ¬ p i) : g i = 0 :=
    supportingMargin_eq_zero_of_notContact hx hy i (hb i) (fun h => hi ((ht i).mp h))
  have hglobal : Tendsto (prefixMean g) atTop (𝓝 α) :=
    ca_supporting_margin_conservation_of_threshold_scales hk hα ha hc hz hsc
  have hl (R : ℕ) := ca_signed_margin_weak_of_PG R ha hz hB hsc hpnt hPG hk hα
  have hflags (R : ℕ) : Tendsto (prefixMean (indicator (fun i => 0 ≤ s R i))) atTop (𝓝 (d R)) := by
    have hnull : (modelSignedMarginLaw δ R (R + 1) : Measure ℝ) (frontier (Ici 0)) = 0 := by
      rw [frontier_Ici]
      exact modelSignedMarginLaw_level_null hδ.le le_rfl R _
    have h := prefix_frequency_of_weak_empirical_limit (hl R) measurableSet_Ici hnull
    rw [measureReal_def, modelSignedMarginLaw_apply measurableSet_Ici] at h
    change Tendsto _ atTop (𝓝 (BorelRenewal.bilateralExp
      {E | 0 ≤ BorelRenewal.localSignedMargin δ R (R + 1) E}).toReal) at h
    rw [BorelRenewal.localSignedMargin_tail hδ.le le_rfl, neg_zero, Real.exp_zero,
      ENNReal.ofReal_one, mul_one] at h
    exact h
  have hband (R : ℕ) := model_margin_small_band_bound_of_weak hδ.le R (R + 1) (hl R)
  have hd : Tendsto d atTop (𝓝 α) := by
    have H := BorelRenewal.windowBase_tendsto δ hδ.le 0
    rw [BorelRenewal.contact_probability_eq hδ hδ'] at H
    have h := (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp H
    change Tendsto d atTop (𝓝 (ENNReal.ofReal (1 - δ)).toReal) at h
    simpa only [δ, sub_sub_cancel, ENNReal.toReal_ofReal hα.le] using h
  exact contact_density_of_conservation_saturation hflag hdom hzero hglobal
    (fun R => ca_local_margin_mean_of_PG R ha hz hB hsc hpnt hPG hk hα hα') hflags hband hd

private theorem localSignedMargin_shiftSample (δ : ℝ) (R : ℕ) (u c : ℤ) (E : BorelRenewal.ExpSample) :
    BorelRenewal.localSignedMargin δ R c (BorelRenewal.shiftSample u E) =
      BorelRenewal.localSignedMargin δ R (u + c) E := by
  have hl : BorelRenewal.leftChart (BorelRenewal.shiftSample u E) c R = BorelRenewal.leftChart E (u + c) R := by
    funext j
    simp only [BorelRenewal.leftChart, BorelRenewal.leftIncrements, BorelRenewal.shiftSample]
    congr 1
    omega
  have hr : BorelRenewal.rightChart (BorelRenewal.shiftSample u E) c R = BorelRenewal.rightChart E (u + c) R := by
    funext j
    simp only [BorelRenewal.rightChart, BorelRenewal.rightIncrements, BorelRenewal.shiftSample]
    congr 1
    omega
  rw [BorelRenewal.localSignedMargin, BorelRenewal.localSignedMargin, hl, hr]
  simp only [BorelRenewal.shiftSample, add_assoc]

private theorem jointUnitWidthMargins_readGapBlock {ι : Type*} (δ : ℝ) (R L : ℕ)
    (u : ι → ℕ) (hu : ∀ j, u j ≤ L) (E : BorelRenewal.ExpSample) (j : ι) :
    jointUnitWidthMargins δ R L u hu (BorelRenewal.readGapBlock 2 (L + localGapCount R) E) j =
      BorelRenewal.localSignedMargin δ R (R + 1 + (u j : ℤ)) E := by
  have hs : subwindowGapBlock R L (u j) (hu j) (BorelRenewal.readGapBlock 2 (L + localGapCount R) E) =
      BorelRenewal.readGapBlock 2 (localGapCount R) (BorelRenewal.shiftSample (u j) E) := by
    funext i
    simp only [subwindowGapBlock, BorelRenewal.readGapBlock, BorelRenewal.shiftSample, Nat.cast_add]
    congr 1
    omega
  rw [jointUnitWidthMargins, hs, unitWidthWindowMargin_eq_integrated_walk,
    BorelRenewal.localSignedMargin_extend_readGapBlock δ R (show (2 : ℤ) ≤ R + 1 - (R : ℤ) + 1 by omega)
      (show (R : ℤ) + 1 + R + 1 < 2 + (localGapCount R : ℤ) by unfold localGapCount; omega),
    localSignedMargin_shiftSample, add_comm (u j : ℤ)]

theorem jointUnitWidthMargins_map_eq_modelMarginLaw {ι : Type*} [Fintype ι] (δ : ℝ) (R L : ℕ)
    (u : ι → ℕ) (hu : ∀ j, u j ≤ L) :
    (exponentialGapProduct (L + localGapCount R)).map (jointUnitWidthMargins δ R L u hu) =
      modelMarginLaw δ R (fun j => (u j : ℤ)) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [ProbabilityMeasure.toMeasure_map, modelMarginLaw, ProbabilityMeasure.toMeasure_map]
  have hr := BorelRenewal.readGapBlock_measurePreserving 2 (L + localGapCount R)
  have hv := BorelRenewal.shiftSample_preserving (R + 1)
  let f (E : BorelRenewal.ExpSample) (j : ι) := BorelRenewal.localSignedMargin δ R (u j : ℤ) E
  have hm : Measurable f := measurable_pi_iff.mpr (fun _ => BorelRenewal.measurable_localSignedMargin ..)
  change Measure.map (jointUnitWidthMargins δ R L u hu) (BorelRenewal.iidExp _) =
    Measure.map f BorelRenewal.bilateralExp
  rw [← hr.map_eq, Measure.map_map (continuous_jointUnitWidthMargins δ R L u hu).measurable hr.measurable]
  conv_rhs => rw [← hv.map_eq, Measure.map_map hm hv.measurable]
  congr 1
  funext E j
  simp only [Function.comp_apply, f, localSignedMargin_shiftSample, jointUnitWidthMargins_readGapBlock]

theorem ca_joint_signed_margin_weak_of_PG {a : ℕ → ℕ} {z : ℕ → ℝ} {γ α : ℝ} {k B : ℕ}
    {ι : Type*} [Fintype ι] (R L : ℕ) (u : ι → ℕ) (hu : ∀ j, u j ≤ L)
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hB : ClassicalCAMaxMultiplicityBound B) (hsc : CAThresholdScales a z γ)
    (hpnt : PrimeRankAsymptotic) (hPG : PrimeGapProductHypothesis) (hk : 0 < k) (hα : 0 < α) :
    Tendsto (empiricalProbability (fun i j => localSignedSupportingMargin (caX α a) (caY k a) R
      (i + u j + 1))) atTop (𝓝 (modelMarginLaw (1 - α) R (fun j => (u j : ℤ)))) := by
  have h := ca_joint_local_margin_weak_of_PG R L u hu ha hz hB hsc hpnt hPG hk hα
  rw [jointUnitWidthMargins_map_eq_modelMarginLaw] at h
  apply (empiricalProbability_tendsto_iff_shift (fun i j =>
    localSignedSupportingMargin (caX α a) (caY k a) R (i + u j + 1)) R).mpr
  simpa only [add_assoc, add_left_comm R] using h

def modelContactPattern (A : ℤ → Set BorelRenewal.ExpSample) (F : Finset ℕ) (bits : ℕ → Bool) :
    Set BorelRenewal.ExpSample :=
  BorelRenewal.contactPatternEvent A (F.image (fun i : ℕ => (i : ℤ))) (fun j => bits j.toNat)

theorem mem_modelContactPattern_iff {A : ℤ → Set BorelRenewal.ExpSample} {F : Finset ℕ}
    {bits : ℕ → Bool} {E : BorelRenewal.ExpSample} :
    E ∈ modelContactPattern A F bits ↔ ∀ j ∈ F, E ∈ A (j : ℤ) ↔ bits j = true := by
  constructor
  · intro h j hj
    simpa only [Int.toNat_natCast] using h (j : ℤ) (Finset.mem_image_of_mem _ hj)
  · intro h j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    simpa only [Int.toNat_natCast] using h i hi

theorem ca_local_contact_pattern_of_PG {a : ℕ → ℕ} {z : ℕ → ℝ} {γ α : ℝ} {k B : ℕ}
    (F : Finset ℕ) (bits : ℕ → Bool) (R : ℕ) (ha : CATailEnumeration a)
    (hz : SharedThresholdCoordinates a z) (hB : ClassicalCAMaxMultiplicityBound B)
    (hsc : CAThresholdScales a z γ) (hpnt : PrimeRankAsymptotic) (hPG : PrimeGapProductHypothesis)
    (hk : 0 < k) (hα : 0 < α) (hα' : α < 1) :
    Tendsto (prefixMean (indicator (contactPattern F bits (fun i =>
      0 ≤ localSignedSupportingMargin (caX α a) (caY k a) R (i + 1))))) atTop
      (𝓝 (BorelRenewal.bilateralExp
        (modelContactPattern (BorelRenewal.localContactEvent (1 - α) R) F bits)).toReal) := by
  classical
  let u (j : ↥F) : ℕ := j.val
  let root (j : ↥F) : ℤ := u j
  let bit (j : ↥F) : Bool := bits j.val
  let δ := 1 - α
  let Z (i : ℕ) (j : ↥F) := localSignedSupportingMargin (caX α a) (caY k a) R (i + u j + 1)
  let S := signedMarginPattern (Finset.univ : Finset ↥F) bit
  have hl := ca_joint_signed_margin_weak_of_PG R (F.sup id) u (fun j => Finset.le_sup (f := id) j.property)
    ha hz hB hsc hpnt hPG hk hα
  have hnull (j : ↥F) (_ : j ∈ (Finset.univ : Finset ↥F)) :=
    margin_coordinate_level_null (δ := δ) (t := 0) (sub_nonneg.mpr hα'.le) le_rfl R root j
  have h := signedMarginPattern_frequency_of_weak_empirical_limit hl Finset.univ bit hnull
  change Tendsto (prefixMean (indicator (fun i => ∀ j ∈ (Finset.univ : Finset ↥F),
    0 ≤ Z i j ↔ bit j = true))) atTop (𝓝 ((modelMarginLaw δ R root : Measure (↥F → ℝ)).real S)) at h
  have he (i : ℕ) : (∀ j ∈ (Finset.univ : Finset ↥F), 0 ≤ Z i j ↔ bit j = true) ↔
      contactPattern F bits (fun j => 0 ≤ localSignedSupportingMargin (caX α a) (caY k a) R (j + 1)) i := by
    constructor
    · intro H j hj
      exact H ⟨j, hj⟩ (Finset.mem_univ _)
    · intro H j _
      exact H j j.property
  simp_rw [he] at h
  have hm : Measurable (fun (E : BorelRenewal.ExpSample) j => BorelRenewal.localSignedMargin δ R (root j) E) :=
    measurable_pi_iff.mpr (fun _ => BorelRenewal.measurable_localSignedMargin ..)
  rw [measureReal_def, modelMarginLaw, ProbabilityMeasure.map_apply' _ hm.aemeasurable
    (measurableSet_signedMarginPattern _ _)] at h
  have hS : (fun (E : BorelRenewal.ExpSample) j => BorelRenewal.localSignedMargin δ R (root j) E) ⁻¹' S =
      modelContactPattern (BorelRenewal.localContactEvent δ R) F bits := by
    ext E
    rw [mem_modelContactPattern_iff]
    change (∀ j ∈ (Finset.univ : Finset ↥F), 0 ≤ BorelRenewal.localSignedMargin δ R (root j) E ↔ bit j = true) ↔ _
    constructor
    · intro H j hj
      exact H ⟨j, hj⟩ (Finset.mem_univ _)
    · intro H j _
      exact H j j.property
  rwa [hS] at h

theorem ca_contact_pattern_of_PG {a c : ℕ → ℕ} {z : ℕ → ℝ} {γ α : ℝ} {k B : ℕ}
    (F : Finset ℕ) (bits : ℕ → Bool) (ha : CATailEnumeration a) (hc : CAContactIndices k α a c)
    (hz : SharedThresholdCoordinates a z) (hB : ClassicalCAMaxMultiplicityBound B)
    (hsc : CAThresholdScales a z γ) (hpnt : PrimeRankAsymptotic) (hPG : PrimeGapProductHypothesis)
    (hk : 0 < k) (hα : 0 < α) (hα' : α < 1) :
    Tendsto (prefixMean (indicator (contactPattern F bits
      (fun i => FixedLevelFaithful.Contact k α (a (i + 1)))))) atTop
      (𝓝 (BorelRenewal.bilateralExp
        (modelContactPattern (BorelRenewal.globalContactEvent (1 - α)) F bits)).toReal) := by
  let δ := 1 - α
  let p (i : ℕ) := FixedLevelFaithful.Contact k α (a (i + 1))
  let s (R i : ℕ) := localSignedSupportingMargin (caX α a) (caY k a) R (i + 1)
  let g (i : ℕ) := supportingMargin (caX α a) (caY k a) (i + 1)
  let d (R : ℕ) := (BorelRenewal.windowBase δ R).toReal
  have hδ : 0 < δ := sub_pos.mpr hα'
  have hδ' : δ < 1 := sub_lt_self _ hα
  have hx := caX_strictMono ha hα
  have hy := caY_strictMono ha hk
  have hb (i : ℕ) : BddAbove (secant (caX α a) (caY k a) (i + 1) '' Ioi (i + 1)) :=
    rightSecants_bddAbove_of_contact hx (ca_adjacentContacts ha hc 0).2.1 (i + 1)
  have ht (i : ℕ) : IsContact (caX α a) (caY k a) (i + 1) ↔ p i :=
    support_contact_equivalence ha (Nat.succ_pos i)
  have hflag (R i : ℕ) (hi : p i) : 0 ≤ s R i :=
    localSignedSupportingMargin_nonneg_of_contact hx hy R i ((ht i).mpr hi)
  have hdom (R i : ℕ) : g i ≤ max (s R i) 0 := supportingMargin_le_local hx hy R i (hb i)
  have hzero (i : ℕ) (hi : ¬ p i) : g i = 0 :=
    supportingMargin_eq_zero_of_notContact hx hy i (hb i) (fun h => hi ((ht i).mp h))
  have hglobal : Tendsto (prefixMean g) atTop (𝓝 α) :=
    ca_supporting_margin_conservation_of_threshold_scales hk hα ha hc hz hsc
  have hband (R : ℕ) := model_margin_small_band_bound_of_weak hδ.le R (R + 1)
    (ca_signed_margin_weak_of_PG R ha hz hB hsc hpnt hPG hk hα)
  have hd : Tendsto d atTop (𝓝 α) := by
    have H := BorelRenewal.windowBase_tendsto δ hδ.le 0
    rw [BorelRenewal.contact_probability_eq hδ hδ'] at H
    have h := (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp H
    change Tendsto d atTop (𝓝 (ENNReal.ofReal (1 - δ)).toReal) at h
    simpa only [δ, sub_sub_cancel, ENNReal.toReal_ofReal hα.le] using h
  have hpat := BorelRenewal.localPatternEvent_tendsto δ (F.image (fun i : ℕ => (i : ℤ))) (fun j => bits j.toNat)
  have hpt := (ENNReal.continuousAt_toReal (measure_ne_top BorelRenewal.bilateralExp _)).tendsto.comp hpat
  exact contact_pattern_of_conservation_saturation F bits hflag hdom hzero hglobal
    (fun R => ca_local_margin_mean_of_PG R ha hz hB hsc hpnt hPG hk hα hα') hband hd
    (fun R => ca_local_contact_pattern_of_PG F bits R ha hz hB hsc hpnt hPG hk hα hα') hpt

private theorem modelContactPattern_faceWord {r : ℕ} (n : Fin r → ℕ) (δ : ℝ) :
    modelContactPattern (BorelRenewal.globalContactEvent δ) (faceWordSites n) (faceWordBits n) =
      {E | BorelRenewal.FaceWord (BorelRenewal.bilateralPath δ E) (fun j => (faceCut n j : ℤ)) r} := by
  ext E
  let Z := BorelRenewal.bilateralPath δ E
  let p (i : ℕ) := BorelRenewal.SupportContact Z univ (i : ℤ)
  have he : E ∈ modelContactPattern (BorelRenewal.globalContactEvent δ) (faceWordSites n) (faceWordBits n) ↔
      contactPattern (faceWordSites n) (faceWordBits n) p 0 := by
    rw [mem_modelContactPattern_iff]
    simp only [contactPattern, p, zero_add]
    rfl
  rw [he, contactPattern_faceWord_iff]
  change (p 0 ∧ ∀ j < r, AdjacentContactIndices p (0 + faceCut n j) (0 + faceCut n (j + 1))) ↔
    (BorelRenewal.SupportContact Z univ (faceCut n 0 : ℤ) ∧
      ∀ j < r, BorelRenewal.NextContact Z (faceCut n j : ℤ) (faceCut n (j + 1) : ℤ))
  constructor
  · rintro ⟨h0, hh⟩
    refine ⟨by simpa only [p, faceCut_zero, Nat.cast_zero] using h0, fun j hj => ?_⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hh j hj
    simp only [zero_add] at h₁ h₂ h₃ h₄
    refine ⟨by exact_mod_cast h₁, h₂, h₃, ?_⟩
    intro b hb₁ hb₂ hb₃
    have hb : 0 ≤ b := (Int.natCast_nonneg (faceCut n j)).trans hb₁.le
    have hcast := Int.toNat_of_nonneg hb
    exact h₄ b.toNat (by exact_mod_cast (show (faceCut n j : ℤ) < (b.toNat : ℤ) by rwa [hcast]))
      (by exact_mod_cast (show (b.toNat : ℤ) < (faceCut n (j + 1) : ℤ) by rwa [hcast]))
      (by change BorelRenewal.SupportContact Z univ (b.toNat : ℤ); rwa [hcast])
  · rintro ⟨h₀, h⟩
    refine ⟨by simpa only [p, faceCut_zero, Nat.cast_zero] using h₀, fun j hj => ?_⟩
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h j hj
    simp only [zero_add]
    exact ⟨by exact_mod_cast h₁, h₂, h₃, fun b hL hR hb =>
      h₄ (b : ℤ) (by exact_mod_cast hL) (by exact_mod_cast hR) hb⟩

private theorem model_faceWord_real_probability {r : ℕ} (n : Fin r → ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1) :
    (BorelRenewal.bilateralExp
      (modelContactPattern (BorelRenewal.globalContactEvent δ) (faceWordSites n) (faceWordBits n))).toReal =
        (1 - δ) * ∏ j, (BorelRenewal.borelMass δ (n j)).toReal := by
  rw [modelContactPattern_faceWord,
    BorelRenewal.global_facePattern_probability n hδ hδ'
      (fun a b hab => by exact_mod_cast faceCut_strictMono n hab)
      (fun j => by have h := faceCut_succ n j; rw [h]; push_cast; ring),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hδ'.le), ENNReal.toReal_prod]

theorem ca_joint_contact_spacing_of_PG {a c : ℕ → ℕ} {z : ℕ → ℝ} {γ α : ℝ}
    {k B r : ℕ} (n : Fin r → ℕ) (ha : CATailEnumeration a) (hc : CAContactIndices k α a c)
    (hz : SharedThresholdCoordinates a z) (hB : ClassicalCAMaxMultiplicityBound B)
    (hsc : CAThresholdScales a z γ) (hpnt : PrimeRankAsymptotic) (hPG : PrimeGapProductHypothesis)
    (hk : 0 < k) (hα : 0 < α) (hα' : α < 1) :
    Tendsto (prefixMean (indicator (fun J => ∀ j : Fin r,
      c (J + j.val + 1) - c (J + j.val) = n j + 1))) atTop
      (𝓝 (∏ j, (BorelRenewal.borelMass (1 - α) (n j)).toReal)) := by
  let p (i : ℕ) := FixedLevelFaithful.Contact k α (a (i + 1))
  let q := contactPattern (faceWordSites n) (faceWordBits n) p
  have hq (i : ℕ) (hi : q i) : p i := ((contactPattern_faceWord_iff n p i).mp hi).1
  obtain ⟨hc', hp⟩ := ca_observedContactIndices ha hc
  have hD := ca_contact_density_of_PG ha hc hz hB hsc hpnt hPG hk hα hα'
  have hQ := ca_contact_pattern_of_PG (faceWordSites n) (faceWordBits n) ha hc hz hB hsc hpnt hPG hk hα hα'
  have hQ' : Tendsto (prefixMean (indicator q)) atTop
      (𝓝 (α * ∏ j, (BorelRenewal.borelMass (1 - α) (n j)).toReal)) := by
    rw [model_faceWord_real_probability n (sub_pos.mpr hα') (sub_lt_self _ hα), sub_sub_cancel] at hQ
    exact hQ
  have h := contact_rooted_frequency_of_site_frequency hc' hp hq hα hD hQ'
  rw [mul_comm α, mul_div_cancel_right₀ _ hα.ne'] at h
  have he (J : ℕ) : q (c J - 1) ↔
      ∀ j : Fin r, c (J + j.val + 1) - c (J + j.val) = n j + 1 := by
    have hf := contactPattern_faceWord_at_contact_iff n hc' hp J
    change q (c J - 1) ↔ _ at hf
    rw [hf]
    have hpos := ca_contact_index_pos ha hc
    refine forall_congr' fun j => ?_
    change (c (J + j.val + 1) - 1) - (c (J + j.val) - 1) = n j + 1 ↔ _
    have h₁ := hpos (J + j.val)
    have h₂ := hpos (J + j.val + 1)
    omega
  simpa only [he] using h

theorem ca_joint_prime_jump_of_PG {a c : ℕ → ℕ} {z : ℕ → ℝ} {γ α : ℝ}
    {k B r : ℕ} (n : Fin r → ℕ) (ha : CATailEnumeration a) (hc : CAContactIndices k α a c)
    (hz : SharedThresholdCoordinates a z) (hB : ClassicalCAMaxMultiplicityBound B)
    (hsc : CAThresholdScales a z γ) (hpnt : PrimeRankAsymptotic) (hPG : PrimeGapProductHypothesis)
    (hk : 0 < k) (hα : 0 < α) (hα' : α < 1) :
    Tendsto (prefixMean (indicator (fun J => ∀ j : Fin r, caPrimeJumpSize a c (J + j.val) = n j + 1))) atTop
      (𝓝 (∏ j, (BorelRenewal.borelMass (1 - α) (n j)).toReal)) := by
  have hD := ca_contact_density_of_PG ha hc hz hB hsc hpnt hPG hk hα hα'
  have hL := ca_joint_contact_spacing_of_PG n ha hc hz hB hsc hpnt hPG hk hα hα'
  exact joint_nat_word_of_vanishing_mean_discrepancy n
    (fun j => (ca_face_discrepancy ha hc hz hk hα hα' j).1)
    (ca_discrepancy_mean_zero ha hc hz hB hsc hk hα hα' hD) hL

theorem ca_coupled_contact_spacing_and_prime_jump_of_PG {a c : ℕ → ℕ} {z : ℕ → ℝ} {γ α : ℝ}
    {k B r : ℕ} (n m : Fin r → ℕ) (ha : CATailEnumeration a) (hc : CAContactIndices k α a c)
    (hz : SharedThresholdCoordinates a z) (hB : ClassicalCAMaxMultiplicityBound B)
    (hsc : CAThresholdScales a z γ) (hpnt : PrimeRankAsymptotic) (hPG : PrimeGapProductHypothesis)
    (hk : 0 < k) (hα : 0 < α) (hα' : α < 1) :
    Tendsto (prefixMean (indicator (fun J => ∀ j : Fin r,
      caContactSpacing c (J + j.val) = n j + 1 ∧ caPrimeJumpSize a c (J + j.val) = m j + 1))) atTop
      (𝓝 (if n = m then ∏ j, (BorelRenewal.borelMass (1 - α) (n j)).toReal else 0)) := by
  have hD := ca_contact_density_of_PG ha hc hz hB hsc hpnt hPG hk hα hα'
  exact coupled_nat_words_of_vanishing_mean_discrepancy n m
    (fun j => (ca_face_discrepancy ha hc hz hk hα hα' j).1)
    (ca_discrepancy_mean_zero ha hc hz hB hsc hk hα hα' hD)
    (ca_joint_contact_spacing_of_PG n ha hc hz hB hsc hpnt hPG hk hα hα')

theorem ca_zero_skip_frequencies_of_PG {a c : ℕ → ℕ} {z : ℕ → ℝ} {γ α : ℝ} {k B : ℕ}
    (ha : CATailEnumeration a) (hc : CAContactIndices k α a c)
    (hz : SharedThresholdCoordinates a z) (hB : ClassicalCAMaxMultiplicityBound B)
    (hsc : CAThresholdScales a z γ) (hpnt : PrimeRankAsymptotic) (hPG : PrimeGapProductHypothesis)
    (hk : 0 < k) (hα : 0 < α) (hα' : α < 1) :
    Tendsto (prefixMean (indicator (fun j => caContactSpacing c j = 1))) atTop (𝓝 (Real.exp (α - 1))) ∧
    Tendsto (prefixMean (indicator (fun j => caContactSpacing c j = 1 ∧
      Nat.Prime (a (c (j + 1)) / a (c j))))) atTop (𝓝 (Real.exp (α - 1))) := by
  have h := ca_joint_contact_spacing_of_PG (fun _ : Fin 1 => 0) ha hc hz hB hsc hpnt hPG hk hα hα'
  have he (J : ℕ) : (∀ j : Fin 1, c (J + j.val + 1) - c (J + j.val) = (0 : ℕ) + 1) ↔
      caContactSpacing c J = 1 := by
    rw [Fin.forall_fin_one]
    rfl
  have hBorel := BorelRenewal.borelMass_zero_skip (1 - α)
  simp only [he, Fin.prod_univ_one, hBorel, ENNReal.toReal_ofReal (Real.exp_nonneg _), neg_sub] at h
  exact ⟨h, ca_prime_zero_skip_frequency_of_spacing ha hc.strictMono
    (ca_exceptional_face_mean_zero ha hc hz hB hsc hα (ca_contact_density_of_PG ha hc hz hB hsc hpnt hPG hk hα hα')) h⟩

theorem ca_first_moments_of_PG {a c : ℕ → ℕ} {z : ℕ → ℝ} {γ α : ℝ} {k B : ℕ}
    (ha : CATailEnumeration a) (hc : CAContactIndices k α a c)
    (hz : SharedThresholdCoordinates a z) (hB : ClassicalCAMaxMultiplicityBound B)
    (hsc : CAThresholdScales a z γ) (hpnt : PrimeRankAsymptotic) (hPG : PrimeGapProductHypothesis)
    (hk : 0 < k) (hα : 0 < α) (hα' : α < 1) :
    Tendsto (prefixMean (fun j => (caContactSpacing c j : ℝ))) atTop (𝓝 (1 / α)) ∧
      Tendsto (prefixMean (fun j => (caPrimeJumpSize a c j : ℝ))) atTop (𝓝 (1 / α)) :=
  ca_first_moments_of_density ha hc hz hB hsc hk hα hα'
    (ca_contact_density_of_PG ha hc hz hB hsc hpnt hPG hk hα hα')

end

end CAFrequency

#check @CAFrequency.primeGap_modelMargins_of_PG
#check @CAFrequency.margin_coordinate_level_null
#check @CAFrequency.unitWidthWindowMargin_eq_integrated_walk
#check @CAFrequency.ca_signed_margin_weak_of_PG
#check @CAFrequency.ca_local_margin_mean_of_PG
#check @CAFrequency.ca_contact_density_of_PG
#check @CAFrequency.ca_contact_pattern_of_PG
#check @CAFrequency.ca_joint_contact_spacing_of_PG
#check @CAFrequency.ca_joint_prime_jump_of_PG
#check @CAFrequency.ca_coupled_contact_spacing_and_prime_jump_of_PG
#check @CAFrequency.ca_zero_skip_frequencies_of_PG
#check @CAFrequency.ca_first_moments_of_PG
#print axioms CAFrequency.primeGap_modelMargins_of_PG
#print axioms CAFrequency.margin_coordinate_level_null
#print axioms CAFrequency.unitWidthWindowMargin_eq_integrated_walk
#print axioms CAFrequency.ca_signed_margin_weak_of_PG
#print axioms CAFrequency.ca_local_margin_mean_of_PG
#print axioms CAFrequency.ca_contact_density_of_PG
#print axioms CAFrequency.ca_contact_pattern_of_PG
#print axioms CAFrequency.ca_joint_contact_spacing_of_PG
#print axioms CAFrequency.ca_joint_prime_jump_of_PG
#print axioms CAFrequency.ca_coupled_contact_spacing_and_prime_jump_of_PG
#print axioms CAFrequency.ca_zero_skip_frequencies_of_PG
#print axioms CAFrequency.ca_first_moments_of_PG
