import PaperIII.Families
import PaperIII.Sparsity

open Filter CAFrequency
open scoped Topology
namespace PaperIII
noncomputable section

/-- The nonpositive-intercept restriction in Musin's maximum-preserving
family, in the complete CA index convention. -/
def maxPreservingContact (x y : ℕ → ℝ) (i : ℕ) : Prop :=
  0 < i ∧ ∃ A : ℝ, 0 < A ∧ ∃ B : ℝ, 0 ≤ B ∧
    (∀ j, y j ≤ A * x j - B) ∧ y i = A * x i - B

theorem maxPreservingContact_contact {x y : ℕ → ℝ} {i : ℕ}
    (h : maxPreservingContact x y i) : contact x y i := by
  obtain ⟨hi,A,hA,B,_,hle,he⟩ := h
  refine ⟨hi,A,hA.le,fun j => (hle j).trans_eq ?_⟩
  rw [he]
  ring

theorem density_zero_of_subset {x y : ℕ → ℝ} {p : ℕ → Prop}
    (hp : ∀ i, p i → contact x y i) (h : Tendsto (density x y) atTop (𝓝 0)) :
    Tendsto (prefixMean (indicator p)) atTop (𝓝 0) := by
  classical
  refine tendsto_const_nhds.squeeze h (fun N => ?_) (fun N => ?_)
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => indicator_nonneg p i)
  · apply prefixMean_mono
    intro i
    by_cases hi : p i
    · simp [indicator, hi, hp i hi]
    · simpa only [indicator, hi, ite_false] using indicator_nonneg (contact x y) i

variable {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ} {k B : ℕ}

/-- The zero-density assertions of Corollary 2 for the two arithmetic
families and the maximum-preserving family. -/
theorem ca_principal_families_sparse
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hB : ClassicalCAMaxMultiplicityBound B) (hsc : CAThresholdScales a z γ)
    (hpnt : PrimeRankAsymptotic) (hk : 0 < k) {b β η : ℝ}
    (hb : 0 < b) (hβ : 0 < β) (hβ1 : β < 1) (hη : 1 < η)
    (hsieve : SelbergTupleUpperBound) (hmajor : TupleSingularSeriesMajorant)
    (hmean : TotientRatioPowerMean) :
    Tendsto (density (abscissa (arithmeticPower b β) a) (caY k a)) atTop (𝓝 0) ∧
    Tendsto (density (abscissa (arithmeticLogPower b η) a) (caY k a)) atTop (𝓝 0) ∧
    Tendsto (prefixMean (indicator
      (maxPreservingContact (abscissa (robinPower k) a) (caY k a)))) atTop (𝓝 0) := by
  refine ⟨ca_critical_density_zero ha hz hB hsc hpnt hk (arithmeticPower_regular hb hβ)
    (tendsto_curvature_arithmeticPower hb hβ hβ1) hsieve hmajor hmean,
    ca_critical_density_zero ha hz hB hsc hpnt hk (arithmeticLogPower_regular hb (zero_lt_one.trans hη))
    (tendsto_curvature_arithmeticLogPower hb hη) hsieve hmajor hmean,
    density_zero_of_subset (fun _ => maxPreservingContact_contact) ?_⟩
  exact ca_critical_density_zero ha hz hB hsc hpnt hk (robinPower_regular hk)
    (tendsto_curvature_robinPower hk) hsieve hmajor hmean

end
end PaperIII
