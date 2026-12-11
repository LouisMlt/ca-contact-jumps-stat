import CAFrequency.EmpiricalTransfer
import BorelRenewal.LocalBlocks

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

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

end

end CAFrequency

#check @CAFrequency.primeGap_modelMargins_of_PG
#check @CAFrequency.margin_coordinate_level_null
#print axioms CAFrequency.primeGap_modelMargins_of_PG
#print axioms CAFrequency.margin_coordinate_level_null
