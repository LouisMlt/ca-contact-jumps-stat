module

public import Mathlib.Data.Int.Interval
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The lattice count in the proof of Lemma 5. The index of a fiber records
all the fixed shift coordinates. The remaining shift is an integer. -/
open scoped BigOperators
@[expose] public section
namespace PaperIII
noncomputable section

theorem affine_fiber_card_le (F : Finset ℤ) {b c η : ℝ} (hb : b ≠ 0) (hη : 0 ≤ η)
    (hF : ∀ j ∈ F, |b * (j : ℝ) - c| ≤ η) :
    (F.card : ℝ) ≤ 2 * η / |b| + 1 := by
  by_cases he : F.Nonempty
  · let u := F.min' he
    let v := F.max' he
    have huv : u ≤ v := F.min'_le_max' he
    have hu := abs_le.mp (hF u (F.min'_mem he))
    have hv := abs_le.mp (hF v (F.max'_mem he))
    have hgap : |b * ((v : ℝ) - u)| ≤ 2 * η :=
      abs_le.mpr ⟨by linarith only [hv.1, hu.2], by linarith only [hv.2, hu.1]⟩
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (Int.cast_le.mpr huv))] at hgap
    have hlen : (v : ℝ) - u ≤ 2 * η / |b| :=
      (le_div_iff₀ (abs_pos.mpr hb)).mpr (by rwa [mul_comm])
    have hsub : F ⊆ Finset.Icc u v := by
      intro i hi
      exact Finset.mem_Icc.mpr ⟨F.min'_le i hi, F.le_max' i hi⟩
    have hcard : (F.card : ℝ) ≤ ((Finset.Icc u v).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    have hcast : ((Finset.Icc u v).card : ℝ) = (v : ℝ) + 1 - u := by
      exact_mod_cast Int.card_Icc_of_le (a := u) (b := v) (by omega)
    rw [hcast] at hcard
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp he, Finset.card_empty, Nat.cast_zero]
    positivity

/-- Summing the single-coordinate count over the possible fixed coordinates
gives the slab count. The offsets may vary with the fixed coordinates. -/
theorem affine_slab_fibers_card_le {ι : Type*} (T : Finset ι) (F : ι → Finset ℤ)
    {b η : ℝ} (hb : b ≠ 0) (hη : 0 ≤ η) {c : ι → ℝ}
    (hF : ∀ i ∈ T, ∀ j ∈ F i, |b * (j : ℝ) - c i| ≤ η) :
    ((T.sigma F).card : ℝ) ≤ (T.card : ℝ) * (2 * η / |b| + 1) := by
  rw [Finset.card_sigma, Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ T, (2 * η / |b| + 1) :=
      Finset.sum_le_sum fun i hi => affine_fiber_card_le (F i) hb hη (hF i hi)
    _ = _ := by simp

end
end PaperIII
