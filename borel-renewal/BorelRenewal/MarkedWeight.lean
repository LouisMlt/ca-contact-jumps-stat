module

public import BorelRenewal.Factorization
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

@[expose] public section

namespace BorelRenewal

/-- Interior face lengths are indexed by their number of internal increments. -/
noncomputable def borelMass (δ : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-δ * ((n + 1 : ℕ) : ℝ)) *
    (δ * ((n + 1 : ℕ) : ℝ)) ^ n / (n + 1).factorial)

theorem expMeasure_one_Ici {x : ℝ} (hx : 0 ≤ x) :
    expMeasure 1 (Ici x) = ENNReal.ofReal (Real.exp (-x)) := by
  have hnull : expMeasure 1 {x} = 0 := by
    rw [expMeasure_one_eq_withDensity]
    exact withDensity_absolutelyContinuous _ _ (measure_singleton x)
  rw [← measure_congr (Ioi_ae_eq_Ici' hnull), expMeasure_one_Ioi hx]

/-- Independent increments inside the marked word and at its cuts. -/
abbrev MarkedBlocks {k : ℕ} (n : Fin k → ℕ) := (i : Fin k) → Chart (n i)

noncomputable def markedInput {k : ℕ} (n : Fin k → ℕ) :
    Measure (MarkedBlocks n × Chart (k + 1)) :=
  (Measure.pi fun i => iidExp (n i)).prod (iidExp (k + 1))

/-- At a cut, the inward residuals from the left and from the right add to the
minimum exponential increment. The exterior residuals are `a` and `-b`. -/
noncomputable def markedThreshold {k : ℕ} {n : Fin k → ℕ} (δ a b : ℝ)
    (u : MarkedBlocks n) (i : Fin (k + 1)) : ℝ :=
  δ + Fin.cons (α := fun _ => ℝ) a (fun j => lastResidual δ (u j)) i -
    Fin.snoc (α := fun _ => ℝ) (fun j => firstResidual δ (u j)) (-b) i

def markedEvent {k : ℕ} (n : Fin k → ℕ) (δ a b : ℝ) :
    Set (MarkedBlocks n × Chart (k + 1)) :=
  {x | (∀ i, x.1 i ∈ residualPolytope (n i) δ) ∧
    ∀ i, markedThreshold δ a b x.1 i ≤ x.2 i}

theorem measurable_markedThreshold {Ω : Type*} [MeasurableSpace Ω]
    {k : ℕ} {n : Fin k → ℕ} {a b : Ω → ℝ} (ha : Measurable a) (hb : Measurable b)
    {u : Ω → MarkedBlocks n} (hu : Measurable u) (δ : ℝ) (i : Fin (k + 1)) :
    Measurable (fun w => markedThreshold δ (a w) (b w) (u w) i) := by
  unfold markedThreshold
  refine Measurable.sub (measurable_const.add ?_) ?_
  · refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cons_zero] using ha
    · simp only [Fin.cons_succ]
      exact (continuous_lastResidual δ).measurable.comp ((measurable_pi_apply _).comp hu)
  · refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using hb.fun_neg
    · simp only [Fin.snoc_castSucc]
      exact (continuous_firstResidual δ).measurable.comp ((measurable_pi_apply _).comp hu)

theorem measurableSet_markedEvent {k : ℕ} (n : Fin k → ℕ) (δ a b : ℝ) :
    MeasurableSet (markedEvent n δ a b) := by
  simp only [markedEvent, Set.ofPred_and, Set.ofPred_forall]
  apply MeasurableSet.inter
  · exact MeasurableSet.iInter fun i =>
      (measurableSet_residualPolytope _ _).preimage ((measurable_pi_apply i).comp measurable_fst)
  · exact MeasurableSet.iInter fun i => measurableSet_le
      (measurable_markedThreshold measurable_const measurable_const measurable_fst δ i)
      ((measurable_pi_apply i).comp measurable_snd)

private theorem sum_markedThreshold {k : ℕ} {n : Fin k → ℕ} (δ a b : ℝ)
    (u : MarkedBlocks n) :
    (∑ i, markedThreshold δ a b u i) =
      δ + a + b + ∑ j, (((n j + 1 : ℕ) : ℝ) * δ - ∑ i, u j i) := by
  unfold markedThreshold
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Fin.sum_cons, Fin.sum_snoc]
  have ht :
      (∑ j, lastResidual δ (u j)) - (∑ j, firstResidual δ (u j)) =
        ∑ j, ((n j : ℝ) * δ - ∑ i, u j i) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j _ => last_sub_first_residual δ (u j))
  simp only [Nat.cast_add, Nat.cast_one, add_mul, one_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at ht ⊢
  linarith only [ht]

private noncomputable def markedIntegrand {n : ℕ} (δ : ℝ) (u : Chart n) : ℝ≥0∞ :=
  (residualPolytope n δ).indicator
    (fun v => ENNReal.ofReal (Real.exp (-((n + 1 : ℕ) : ℝ) * δ + ∑ i, v i))) u

private theorem measurable_markedIntegrand (n : ℕ) (δ : ℝ) :
    Measurable (fun u : Chart n => markedIntegrand δ u) :=
  (by fun_prop : Measurable (fun v : Chart n =>
    ENNReal.ofReal (Real.exp (-((n + 1 : ℕ) : ℝ) * δ + ∑ i, v i)))).indicator
      (measurableSet_residualPolytope n δ)

private theorem lintegral_markedIntegrand (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (∫⁻ u, markedIntegrand δ u ∂iidExp n) = borelMass δ n := by
  have hp : Measurable (fun u : Chart n => ∏ i, exponentialPDF 1 (u i)) :=
    Finset.measurable_prod _ fun i _ => measurable_exponentialPDF_one.comp (measurable_pi_apply i)
  unfold markedIntegrand borelMass
  rw [lintegral_indicator (measurableSet_residualPolytope n δ), iidExp_withDensity,
    setLIntegral_withDensity_eq_setLIntegral_mul _ hp (by fun_prop)
      (measurableSet_residualPolytope n δ), ← normalized_volume_borel_mass n hδ]
  calc
    _ = ∫⁻ _ in residualPolytope n δ, ENNReal.ofReal (Real.exp (-((n + 1 : ℕ) : ℝ) * δ)) := by
      refine setLIntegral_congr_fun (measurableSet_residualPolytope n δ) fun u hu => ?_
      rw [Pi.mul_apply, exp_density_on_nonnegative hu.1, ← ENNReal.ofReal_mul (Real.exp_nonneg _),
        ← Real.exp_add]
      congr 2
      ring
    _ = _ := by simp

/-- The same two exterior slope offsets give exactly the same factor for every word.
Each inserted block contributes its Borel mass, including in the empty-word case. -/
theorem marked_probability {k : ℕ} (n : Fin k → ℕ) {δ a b : ℝ}
    (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    markedInput n (markedEvent n δ a b) =
      ENNReal.ofReal (Real.exp (-(δ + a + b))) * ∏ i, borelMass δ (n i) := by
  classical
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  unfold markedInput
  rw [Measure.prod_apply (measurableSet_markedEvent n δ a b)]
  have hs (u : MarkedBlocks n) :
      iidExp (k + 1) (Prod.mk u ⁻¹' markedEvent n δ a b) =
        ENNReal.ofReal (Real.exp (-(δ + a + b))) * ∏ i, markedIntegrand δ (u i) := by
    by_cases hu : ∀ i, u i ∈ residualPolytope (n i) δ
    · have he : Prod.mk u ⁻¹' markedEvent n δ a b =
          univ.pi (fun i => Ici (markedThreshold δ a b u i)) := by
        ext x
        simp [markedEvent, hu, Pi.le_def]
      have huL (i) : 0 ≤ Fin.cons (α := fun _ => ℝ) a (fun j => lastResidual δ (u j)) i := by
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa only [Fin.cons_zero] using ha
        · simpa only [Fin.cons_succ] using (endpoints_sign δ (hu j)).2
      have huR (i) : Fin.snoc (α := fun _ => ℝ) (fun j => firstResidual δ (u j)) (-b) i ≤ 0 := by
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa only [Fin.snoc_last] using neg_nonpos.mpr hb
        · simpa only [Fin.snoc_castSucc] using (endpoints_sign δ (hu j)).1
      have hp (i) : 0 ≤ markedThreshold δ a b u i := by
        unfold markedThreshold
        linarith only [hδ, huL i, huR i]
      rw [he, iidExp, Measure.pi_pi]
      simp_rw [expMeasure_one_Ici (hp _), markedIntegrand, indicator_of_mem (hu _)]
      rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _),
        ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => Real.exp_nonneg _),
        ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_sum, ← Real.exp_sum,
        ← Real.exp_add, Finset.sum_neg_distrib, sum_markedThreshold]
      congr 2
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      simp only [neg_mul, Finset.sum_neg_distrib]
      ring
    · obtain ⟨i, hi⟩ := not_forall.mp hu
      have he : Prod.mk u ⁻¹' markedEvent n δ a b = ∅ := by
        ext x
        exact iff_false_intro fun (hx : _ ∧ _) => hi (hx.1 i)
      rw [he, measure_empty, Finset.prod_eq_zero (Finset.mem_univ i)
        (indicator_of_notMem hi _), mul_zero]
  simp_rw [hs]
  have hm : Measurable (fun u : MarkedBlocks n => ∏ i, markedIntegrand δ (u i)) :=
    Finset.measurable_prod _ fun i _ =>
      (measurable_markedIntegrand _ _).comp (measurable_pi_apply i)
  rw [lintegral_const_mul _ hm,
    lintegral_pi_product _ _ (fun i => measurable_markedIntegrand (n i) δ)]
  simp_rw [lintegral_markedIntegrand _ hδ]

end BorelRenewal
