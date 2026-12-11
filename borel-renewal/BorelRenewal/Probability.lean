module

public import BorelRenewal.Hull
public import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

open scoped ENNReal BigOperators
open MeasureTheory ProbabilityTheory Set

@[expose] public section

namespace BorelRenewal

set_option backward.isDefEq.respectTransparency false in
theorem lintegral_pi_product {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)]
    (f : ∀ i, X i → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    (∫⁻ x, ∏ i, f i (x i) ∂Measure.pi μ) = ∏ i, ∫⁻ x, f i x ∂μ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm := (measurePreserving_piFinSuccAbove μ 0).symm
    rw [MeasurePreserving.lintegral_map_equiv (fun x => ∏ i, f i (x i)) (MeasurableEquiv.piFinSuccAbove X 0).symm hm]
    simp_rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
      Fin.prod_univ_succ, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_succ,
      Fin.zero_succAbove, cast_eq, Fin.cons_zero]
    let g (x : (i : Fin n) → X i.succ) := ∏ i, f i.succ (x i)
    have hg : Measurable g := Finset.measurable_prod _ fun i _ =>
      (hf i.succ).comp (measurable_pi_apply i)
    have hprod := lintegral_prod_mul (μ := μ 0)
      (ν := Measure.pi (fun i : Fin n => μ i.succ)) (hf 0).aemeasurable hg.aemeasurable
    exact hprod.trans (congrArg _ (ih _ _ (fun i => hf i.succ)))

theorem expMeasure_one_eq_withDensity :
    expMeasure 1 = volume.withDensity (exponentialPDF 1) := rfl

theorem measurable_exponentialPDF_one : Measurable (exponentialPDF 1) :=
  (measurable_exponentialPDFReal 1).ennreal_ofReal

/-- The joint distribution of the independent internal Exp(1) increments. -/
noncomputable def iidExp (n : ℕ) : Measure (Chart n) := Measure.pi fun _ => expMeasure 1

instance iidExp_isProbability (n : ℕ) : IsProbabilityMeasure (iidExp n) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  unfold iidExp
  infer_instance

theorem iidExp_withDensity (n : ℕ) :
    iidExp n = volume.withDensity (fun u : Chart n => ∏ i, exponentialPDF 1 (u i)) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  unfold iidExp
  apply Measure.pi_eq
  intro s hs
  have hmeas : MeasurableSet (univ.pi s) := MeasurableSet.pi countable_univ (fun i _ => hs i)
  rw [withDensity_apply _ hmeas, ← lintegral_indicator hmeas, volume_pi]
  have hfun :
      (univ.pi s).indicator (fun u : Chart n => ∏ i, exponentialPDF 1 (u i)) =
        fun u => ∏ i, (s i).indicator (exponentialPDF 1) (u i) := by
    classical
    funext u
    by_cases hu : u ∈ univ.pi s
    · rw [indicator_of_mem hu]
      exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (hu i trivial) _).symm
    · rw [indicator_of_notMem hu]
      obtain ⟨i, hi⟩ : ∃ i, u i ∉ s i := by simpa using hu
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)).symm
  rw [hfun, lintegral_pi_product _ _ (fun i => measurable_exponentialPDF_one.indicator (hs i))]
  congr 1 with i
  rw [expMeasure_one_eq_withDensity, withDensity_apply _ (hs i), lintegral_indicator (hs i)]

theorem measurableSet_residualPolytope (n : ℕ) (δ : ℝ) :
    MeasurableSet (residualPolytope n δ) := by
  simp only [residualPolytope, Set.ofPred_and, Set.ofPred_forall]
  apply MeasurableSet.inter
  · exact MeasurableSet.iInter fun _ => measurableSet_le measurable_const (by fun_prop)
  · refine MeasurableSet.iInter fun j => measurableSet_le ?_ measurable_const
    unfold chordResidual
    fun_prop

theorem exp_density_on_nonnegative {n : ℕ} {u : Chart n} (hu : ∀ i, 0 ≤ u i) :
    (∏ i, exponentialPDF 1 (u i)) = ENNReal.ofReal (Real.exp (-∑ i, u i)) := by
  simp_rw [exponentialPDF_of_nonneg (hu _), one_mul]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le), ← Real.exp_sum,
    Finset.sum_neg_distrib]

theorem iidExp_chord_event (n : ℕ) (δ : ℝ) :
    iidExp n {u | chordDominates δ u} = iidExp n (residualPolytope n δ) := by
  classical
  have hmeas : MeasurableSet {u : Chart n | chordDominates δ u} := by
    simp only [chordDominates, ofPred_forall]
    refine MeasurableSet.iInter fun j => ?_
    have hset : {u : Chart n | finitePath δ u (j.val + 1) ≤ ↑(j.val + 1) * meanSlope δ u} =
        {u : Chart n | chordResidual δ u (j.val + 1) ≤ 0} := by
      ext u
      simp only [mem_ofPred_eq, ← finite_chordResidual, sub_nonpos]
    rw [hset]
    exact measurableSet_le (by unfold chordResidual; fun_prop) measurable_const
  rw [iidExp_withDensity, withDensity_apply _ hmeas,
    withDensity_apply _ (measurableSet_residualPolytope n δ),
    ← lintegral_indicator hmeas, ← lintegral_indicator (measurableSet_residualPolytope n δ)]
  apply lintegral_congr
  intro u
  by_cases h : ∀ i, 0 ≤ u i
  · have he : u ∈ residualPolytope n δ ↔ chordDominates δ u := by
      exact (residualPolytope_iff_chordDominates δ u).trans (and_iff_right h)
    simp only [indicator_apply, Set.mem_ofPred_eq, he]
  · obtain ⟨i, hi⟩ : ∃ i, u i < 0 := by simpa using h
    have hp : (∏ j, exponentialPDF 1 (u j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (exponentialPDF_of_neg hi)
    simp [Set.indicator_apply, hp]

/-- The endpoint weight for both exposed residuals of a single block, equation (6). -/
noncomputable def weightC (n : ℕ) (δ : ℝ) : ℝ≥0∞ :=
  ∫⁻ u in residualPolytope n δ,
    ENNReal.ofReal (Real.exp (finiteSlope δ u n - finiteSlope δ u 0))

theorem finiteSlope_telescope {n : ℕ} (δ : ℝ) (u : Chart n) :
    finiteSlope δ u n - finiteSlope δ u 0 = (n : ℝ) * δ - ∑ i, u i := by
  have h (k : ℕ) : finiteSlope δ u k = (k : ℝ) * δ -
      ∑ j ∈ Finset.range k, (if hj : j < n then u ⟨j, hj⟩ else 0) := by
    induction k with
    | zero => simp [finiteSlope]
    | succ k ih =>
      rw [finiteSlope, ih, Finset.sum_range_succ, Nat.cast_succ]
      ring
  have hs : (∑ j ∈ Finset.range n, (if hj : j < n then u ⟨j, hj⟩ else 0)) = ∑ i, u i := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  rw [show finiteSlope δ u 0 = 0 from rfl, sub_zero, h n, hs]

/-- Equation (7), including its singleton-block case, for the original integrated walk. -/
theorem one_face_probability (n : ℕ) (δ : ℝ) :
    iidExp n {u | chordDominates δ u} =
      ENNReal.ofReal (Real.exp (-(n : ℝ) * δ)) * weightC n δ := by
  rw [iidExp_chord_event, iidExp_withDensity, withDensity_apply _ (measurableSet_residualPolytope n δ)]
  unfold weightC
  simp_rw [finiteSlope_telescope]
  rw [← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_congr_fun (measurableSet_residualPolytope n δ) fun u hu => ?_
  rw [exp_density_on_nonnegative hu.1, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add]
  congr 2
  ring

end BorelRenewal
