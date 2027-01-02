module

public import Mathlib.Data.Nat.Nth
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Probability.Distributions.Exponential
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

namespace CAFrequency

noncomputable section

def primeAt (j : ℕ) : ℕ := Nat.nth Nat.Prime j

def normalizedPrimeGap (j : ℕ) : ℝ :=
  ((primeAt (j + 1) : ℝ) - primeAt j) / Real.log (primeAt j : ℝ)

def primeGapBlock (r j : ℕ) : Fin r → ℝ := fun h => normalizedPrimeGap (j + h.val)

/-- The empirical probability measure on the first `N+1` observations. -/
def empiricalProbability {Ω : Type*} [MeasurableSpace Ω] (a : ℕ → Ω) (N : ℕ) :
    ProbabilityMeasure Ω := by
  classical
  refine ⟨((N + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (N + 1), Measure.dirac (a i), ⟨?_⟩⟩
  simp only [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply,
    Measure.dirac_apply_of_mem (mem_univ _),
    Finset.sum_const, Finset.card_range, nsmul_one]
  exact ENNReal.inv_mul_cancel
    (ne_of_gt (ENNReal.coe_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos N))))
    (ENNReal.natCast_ne_top _)

theorem empiricalProbability_map {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    (a : ℕ → Ω) (N : ℕ) {f : Ω → Ξ} (hf : Measurable f) :
    (empiricalProbability a N).map f = empiricalProbability (f ∘ a) N := by
  classical
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext
  intro s hs
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply hf hs]
  change (((N + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (N + 1), Measure.dirac (a i))
    (f ⁻¹' s) = (((N + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (N + 1),
      Measure.dirac (f (a i))) s
  simp only [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by
    rw [Measure.dirac_apply' _ (hf hs), Measure.dirac_apply' _ hs]
    rfl

def exponentialGapProduct (r : ℕ) : ProbabilityMeasure (Fin r → ℝ) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure Real.zero_lt_one
  exact (Measure.pi (fun _ : Fin r => expMeasure 1)).toProbabilityMeasure

/-- PG is weak empirical convergence for every fixed positive block length
of consecutive normalized prime gaps. -/
def PrimeGapProductHypothesis : Prop :=
  ∀ r : ℕ, 0 < r → Tendsto (empiricalProbability (primeGapBlock r)) atTop
    (𝓝 (exponentialGapProduct r))

theorem primeGapBlock_continuous_statistics_of_PG (hPG : PrimeGapProductHypothesis)
    {r : ℕ} (hr : 0 < r) {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    {f : (Fin r → ℝ) → Ω} (hf : Continuous f) :
    Tendsto (empiricalProbability (f ∘ primeGapBlock r)) atTop
      (𝓝 ((exponentialGapProduct r).map f)) := by
  simpa only [empiricalProbability_map _ _ hf.measurable] using
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (hPG r hr) hf

theorem primeGapBlock_continuity_set_of_PG (hPG : PrimeGapProductHypothesis)
    {r : ℕ} (hr : 0 < r) {Ω : Type*} [PseudoMetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    {f : (Fin r → ℝ) → Ω} (hf : Continuous f) {s : Set Ω}
    (hnull : ((exponentialGapProduct r).map f : Measure Ω)
      (frontier s) = 0) :
    Tendsto (fun N => (empiricalProbability (f ∘ primeGapBlock r) N : Measure Ω) s) atTop
      (𝓝 (((exponentialGapProduct r).map f : Measure Ω) s)) :=
  ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (primeGapBlock_continuous_statistics_of_PG hPG hr hf) hnull

end

end CAFrequency
