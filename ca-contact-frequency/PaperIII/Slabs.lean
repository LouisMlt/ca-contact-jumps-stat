module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The affine functional in (14) and the finite Cauchy–Schwarz bound
in the proof of (9). -/
open scoped BigOperators
@[expose] public section
namespace PaperIII
noncomputable section

/-- Index zero is the first gap of the block. The central gap has index m-1. -/
def faceWeight (m n : ℕ) (j : Fin (m+n-1)) : ℝ :=
  if j.val + 1 < m then (j.val + 1 : ℕ) / (m : ℝ)
  else if j.val + 1 = m then 1
  else (m+n-1-j.val : ℕ) / (n : ℝ)

def faceAffine (m n : ℕ) (κ : ℝ) (g : Fin (m+n-1) → ℝ) : ℝ :=
  ∑ j, faceWeight m n j * (g j - κ)

theorem faceWeight_centre {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    faceWeight m n ⟨m-1, by omega⟩ = 1 := by
  have he : m - 1 + 1 = m := by omega
  simp [faceWeight, he]

theorem faceWeight_ne_zero {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    faceWeight m n ≠ 0 := by
  intro he
  have h := congrFun he ⟨m-1, by omega⟩
  rw [faceWeight_centre hm hn] at h
  exact one_ne_zero h

/-- The factor from the slab cardinality enters under a square root.
Here T is the complete shift domain and S is its intersection with the slab. -/
theorem sum_slab_weights_le {ι : Type*} {S T : Finset ι} (hST : S ⊆ T)
    {w : ι → ℝ} {δ B C : ℝ}
    (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hcard : (S.card : ℝ) ≤ δ * B) (hmoment : ∑ i ∈ T, (w i)^2 ≤ C * B) :
    ∑ i ∈ S, w i ≤ Real.sqrt (δ * C) * B := by
  have hm := (Finset.sum_le_sum_of_subset_of_nonneg hST (fun i _ _ => sq_nonneg (w i))).trans hmoment
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (r := w) (f := fun _ => (1 : ℝ)) (g := fun j => w j ^ 2) S
    (fun _ _ => zero_le_one) (fun _ _ => sq_nonneg _) (fun _ _ => by rw [one_mul])
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  have h := hcs.trans (mul_le_mul hcard hm (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (mul_nonneg hδ hB))
  have hs := Real.sq_sqrt (mul_nonneg hδ hC)
  have he : (δ * B) * (C * B) = (Real.sqrt (δ*C)*B)^2 := by
    rw [mul_pow, hs]
    ring
  rw [he] at h
  exact le_of_sq_le_sq h (mul_nonneg (Real.sqrt_nonneg _) hB)

end
end PaperIII
