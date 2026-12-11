module

public import BorelRenewal.Probability
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite partition in block-indexed exponential coordinates.
A composition of length n_b+1 in block b reads the original increments in order:
the internal coordinates of a block, then the boundary increment, and so on.
The first boundary slope drop is tested after the first block. -/

open scoped BigOperators ENNReal
open Set MeasureTheory ProbabilityTheory

@[expose] public section

namespace BorelRenewal

noncomputable def firstResidual {n : ℕ} (δ : ℝ) (u : Chart n) : ℝ :=
  finiteSlope δ u 0 - meanSlope δ u

noncomputable def lastResidual {n : ℕ} (δ : ℝ) (u : Chart n) : ℝ :=
  finiteSlope δ u n - meanSlope δ u

theorem last_sub_first_residual {n : ℕ} (δ : ℝ) (u : Chart n) :
    lastResidual δ u - firstResidual δ u = (n : ℝ) * δ - ∑ i, u i := by
  unfold lastResidual firstResidual
  linarith only [finiteSlope_telescope δ u]

@[fun_prop] theorem continuous_finiteSlope {n : ℕ} (δ : ℝ) (k : ℕ) :
    Continuous (fun u : Chart n => finiteSlope δ u k) := by
  induction k with
  | zero => simp [finiteSlope, continuous_const]
  | succ k ih =>
    simp only [finiteSlope]
    by_cases hk : k < n
    · simp only [dite_eq_left hk]
      fun_prop
    · simp only [dite_eq_right hk]
      fun_prop

@[fun_prop] theorem continuous_finitePath {n : ℕ} (δ : ℝ) (k : ℕ) :
    Continuous (fun u : Chart n => finitePath δ u k) := by
  induction k with
  | zero => simp [finitePath, continuous_const]
  | succ k ih =>
    simp only [finitePath]
    fun_prop

@[fun_prop] theorem continuous_firstResidual {n : ℕ} (δ : ℝ) :
    Continuous (fun u : Chart n => firstResidual δ u) := by
  unfold firstResidual meanSlope
  fun_prop

@[fun_prop] theorem continuous_lastResidual {n : ℕ} (δ : ℝ) :
    Continuous (fun u : Chart n => lastResidual δ u) := by
  unfold lastResidual meanSlope
  fun_prop

theorem endpoints_sign {n : ℕ} (δ : ℝ) {u : Chart n} (hu : u ∈ residualPolytope n δ) :
    firstResidual δ u ≤ 0 ∧ 0 ≤ lastResidual δ u := by
  have h := (residualPolytope_iff_chordDominates δ u).mp hu |>.2
  cases n with
  | zero => simp [firstResidual, lastResidual, meanSlope, finitePath, finiteSlope]
  | succ n =>
    have ha := h (0 : Fin (n + 1))
    have hb := h (Fin.last n)
    have hp : finitePath δ u (n + 2) =
        finitePath δ u (n + 1) + finiteSlope δ u (n + 1) := rfl
    have hm : finitePath δ u (n + 2) = ((n + 2 : ℕ) : ℝ) * meanSlope δ u := by
      unfold meanSlope
      field_simp
    constructor
    · simpa [firstResidual, finitePath, finiteSlope] using ha
    · simp only [Fin.val_last] at hb
      have he : ((n + 2 : ℕ) : ℝ) * meanSlope δ u =
          ((n + 1 : ℕ) : ℝ) * meanSlope δ u + meanSlope δ u := by push_cast; ring
      unfold lastResidual
      linarith only [hb, hp, hm, he]

theorem expMeasure_one_Ioi {x : ℝ} (hx : 0 ≤ x) :
    expMeasure 1 (Ioi x) = ENNReal.ofReal (Real.exp (-x)) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have h := ofReal_cdf (expMeasure 1) x
  rw [cdf_expMeasure_eq zero_lt_one, ite_eq_left hx, one_mul] at h
  have he : 0 ≤ 1 - Real.exp (-x) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx))
  rw [← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ, ← h,
    ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ he]
  congr 1
  ring

abbrev Blocks {k : ℕ} (n : Fin (k + 1) → ℕ) := (b : Fin (k + 1)) → Chart (n b)

noncomputable def boundaryShift {k : ℕ} {n : Fin (k + 1) → ℕ}
    (δ : ℝ) (u : Blocks n) (b : Fin k) : ℝ :=
  δ + lastResidual δ (u b.castSucc) - firstResidual δ (u b.succ)

noncomputable def partitionInput {k : ℕ} (n : Fin (k + 1) → ℕ) :
    Measure (Blocks n × Chart k) :=
  (Measure.pi fun b => iidExp (n b)).prod (iidExp k)

/-- In input coordinates the hull constraints are the within-block chord tests and
strictly positive drops between adjacent fitted slopes. -/
def partitionEvent {k : ℕ} (n : Fin (k + 1) → ℕ) (δ : ℝ) : Set (Blocks n × Chart k) :=
  {x | (∀ b, x.1 b ∈ residualPolytope (n b) δ) ∧ ∀ b, boundaryShift δ x.1 b < x.2 b}

theorem measurableSet_partitionEvent {k : ℕ} (n : Fin (k + 1) → ℕ) (δ : ℝ) :
    MeasurableSet (partitionEvent n δ) := by
  simp only [partitionEvent, Set.ofPred_and, Set.ofPred_forall]
  apply MeasurableSet.inter
  · exact MeasurableSet.iInter fun b =>
      (measurableSet_residualPolytope (n b) δ).preimage (by fun_prop)
  · refine MeasurableSet.iInter fun b => measurableSet_lt ?_ (by fun_prop)
    unfold boundaryShift
    fun_prop

noncomputable def exposedResidual {k : ℕ} (b : Fin (k + 1)) {n : ℕ} (δ : ℝ)
    (u : Chart n) : ℝ :=
  (if b = Fin.last k then lastResidual δ u else 0) -
    (if b = 0 then firstResidual δ u else 0)

/-- Depending on the position of the block, this is A, B, J, or C. -/
noncomputable def blockWeight {k : ℕ} (b : Fin (k + 1)) (n : ℕ) (δ : ℝ) : ℝ≥0∞ :=
  ∫⁻ u in residualPolytope n δ, ENNReal.ofReal (Real.exp (exposedResidual b δ u))

noncomputable def weightA (n : ℕ) (δ : ℝ) : ℝ≥0∞ :=
  ∫⁻ u in residualPolytope n δ, ENNReal.ofReal (Real.exp (-firstResidual δ u))

noncomputable def weightB (n : ℕ) (δ : ℝ) : ℝ≥0∞ :=
  ∫⁻ u in residualPolytope n δ, ENNReal.ofReal (Real.exp (lastResidual δ u))

theorem blockWeight_first (k n : ℕ) (δ : ℝ) :
    blockWeight (0 : Fin (k + 2)) n δ = weightA n δ := by
  have h : (0 : Fin (k + 2)) ≠ Fin.last (k + 1) := by
    intro he
    have hv := congrArg Fin.val he
    simp at hv
  simp [blockWeight, exposedResidual, weightA, h]

theorem blockWeight_last (k n : ℕ) (δ : ℝ) :
    blockWeight (Fin.last (k + 1)) n δ = weightB n δ := by
  have h : (0 : Fin (k + 2)) ≠ Fin.last (k + 1) := by
    intro he
    have hv := congrArg Fin.val he
    simp at hv
  simp [blockWeight, exposedResidual, weightB, h.symm]

theorem blockWeight_interior {k : ℕ} (b : Fin (k + 1))
    (hfirst : b ≠ 0) (hlast : b ≠ Fin.last k) (n : ℕ) (δ : ℝ) :
    blockWeight b n δ = volume (residualPolytope n δ) := by
  simp [blockWeight, exposedResidual, hfirst, hlast]

theorem blockWeight_single (n : ℕ) (δ : ℝ) :
    blockWeight (0 : Fin 1) n δ = weightC n δ := by
  have h : (0 : Fin 1) = Fin.last 0 := Subsingleton.elim _ _
  unfold blockWeight weightC
  congr 1
  funext u
  rw [exposedResidual, ite_eq_left h, ite_eq_left rfl]
  unfold firstResidual lastResidual
  congr 2
  ring

private theorem sum_boundaryShift {k : ℕ} {n : Fin (k + 1) → ℕ}
    (δ : ℝ) (u : Blocks n) :
    (∑ b, boundaryShift δ u b) =
      (k : ℝ) * δ + (∑ b, (lastResidual δ (u b) - firstResidual δ (u b))) -
        ∑ b, exposedResidual b δ (u b) := by
  classical
  have hlast : (∑ b : Fin k, lastResidual δ (u b.castSucc)) =
      (∑ b, lastResidual δ (u b)) - lastResidual δ (u (Fin.last k)) := by
    rw [Fin.sum_univ_castSucc, add_sub_cancel_right]
  have hfirst : (∑ b : Fin k, firstResidual δ (u b.succ)) =
      (∑ b, firstResidual δ (u b)) - firstResidual δ (u 0) := by
    rw [Fin.sum_univ_succ, add_sub_cancel_left]
  simp only [boundaryShift, exposedResidual, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, hlast, hfirst, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

private noncomputable def blockIntegrand {k : ℕ} (b : Fin (k + 1)) {n : ℕ} (δ : ℝ)
    (u : Chart n) : ℝ≥0∞ :=
  (residualPolytope n δ).indicator (fun u => ENNReal.ofReal (Real.exp
    (exposedResidual b δ u - (n : ℝ) * δ + ∑ i, u i))) u

private theorem measurable_blockIntegrand {k : ℕ} (b : Fin (k + 1)) (n : ℕ) (δ : ℝ) :
    Measurable (fun u : Chart n => blockIntegrand b δ u) := by
  unfold blockIntegrand exposedResidual
  exact Measurable.indicator (by split_ifs <;> fun_prop) (measurableSet_residualPolytope n δ)

private theorem integral_blockIntegrand {k : ℕ} (b : Fin (k + 1)) (n : ℕ) (δ : ℝ) :
    (∫⁻ u, blockIntegrand b δ u ∂iidExp n) =
      ENNReal.ofReal (Real.exp (-(n : ℝ) * δ)) * blockWeight b n δ := by
  classical
  have hpdf : Measurable (fun u : Chart n => ∏ i, exponentialPDF 1 (u i)) :=
    Finset.measurable_prod _ (fun i _ => measurable_exponentialPDF_one.comp (measurable_pi_apply i))
  unfold blockIntegrand blockWeight
  rw [lintegral_indicator (measurableSet_residualPolytope n δ), iidExp_withDensity,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hpdf _
      (measurableSet_residualPolytope n δ), ← lintegral_const_mul _]
  · refine setLIntegral_congr_fun (measurableSet_residualPolytope n δ) fun u hu => ?_
    rw [Pi.mul_apply, exp_density_on_nonnegative hu.1, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring
  all_goals unfold exposedResidual; split_ifs <;> fun_prop

/-- Equation (7) in block-indexed coordinates for any number of blocks.
The common exponent counts all internal and boundary input increments. -/
theorem finite_partition_probability {k : ℕ} (n : Fin (k + 1) → ℕ)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    partitionInput n (partitionEvent n δ) =
      ENNReal.ofReal (Real.exp (-((k : ℝ) + ∑ b, (n b : ℝ)) * δ)) *
        ∏ b, blockWeight b (n b) δ := by
  classical
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  unfold partitionInput
  rw [Measure.prod_apply (measurableSet_partitionEvent n δ)]
  have hsection (u : Blocks n) :
      iidExp k (Prod.mk u ⁻¹' partitionEvent n δ) =
        ENNReal.ofReal (Real.exp (-(k : ℝ) * δ)) * ∏ b, blockIntegrand b δ (u b) := by
    by_cases h : ∀ b, u b ∈ residualPolytope (n b) δ
    · have he : Prod.mk u ⁻¹' partitionEvent n δ =
          univ.pi (fun b => Ioi (boundaryShift δ u b)) := by
        ext e
        simp [partitionEvent, h]
      have hshift (b : Fin k) : 0 ≤ boundaryShift δ u b := by
        unfold boundaryShift
        linarith only [hδ, (endpoints_sign δ (h b.castSucc)).2, (endpoints_sign δ (h b.succ)).1]
      rw [he, iidExp, Measure.pi_pi]
      simp_rw [expMeasure_one_Ioi (hshift _), blockIntegrand, indicator_of_mem (h _)]
      rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _),
        ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _),
        ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_sum, ← Real.exp_sum,
        ← Real.exp_add, Finset.sum_neg_distrib, sum_boundaryShift]
      simp_rw [last_sub_first_residual, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      congr 2
      simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      ring
    · obtain ⟨b, hb⟩ := not_forall.mp h
      have he : Prod.mk u ⁻¹' partitionEvent n δ = ∅ := by
        ext e
        exact iff_false_intro fun (he : _ ∧ _) => h he.1
      rw [he, measure_empty, Finset.prod_eq_zero (Finset.mem_univ b)
        (indicator_of_notMem hb _), mul_zero]
  simp_rw [hsection]
  have hm : Measurable (fun u : Blocks n => ∏ b, blockIntegrand b δ (u b)) :=
    Finset.measurable_prod _ fun b _ =>
      (measurable_blockIntegrand b (n b) δ).comp (measurable_pi_apply b)
  rw [lintegral_const_mul _ hm,
    lintegral_pi_product _ _ (fun b => measurable_blockIntegrand b _ _)]
  simp_rw [integral_blockIntegrand]
  rw [Finset.prod_mul_distrib, ← mul_assoc,
    ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _),
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_sum, ← Real.exp_add]
  have hex : -(k : ℝ) * δ + (∑ b, -(n b : ℝ) * δ) =
      -((k : ℝ) + ∑ b, (n b : ℝ)) * δ := by
    rw [← Finset.sum_mul, Finset.sum_neg_distrib]
    ring
  rw [hex]

/-- The normalized interior weight is the explicit Borel mass at length n+1. -/
theorem normalized_volume_borel_mass (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ENNReal.ofReal (Real.exp (-((n + 1 : ℕ) : ℝ) * δ)) *
      volume (residualPolytope n δ) =
    ENNReal.ofReal (Real.exp (-δ * ((n + 1 : ℕ) : ℝ)) *
      (δ * ((n + 1 : ℕ) : ℝ)) ^ n / (n + 1).factorial) := by
  rw [volume_residualPolytope n hδ, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  congr 1
  rw [mul_comm δ ((n + 1 : ℕ) : ℝ), mul_div_assoc]
  congr 2
  ring

end BorelRenewal
