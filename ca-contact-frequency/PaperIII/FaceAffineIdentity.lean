module

public import PaperIII.Slabs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The sum of the two triangular contributions to the fixed-face limit. -/
open scoped BigOperators
@[expose] public section
namespace PaperIII
noncomputable section

def gapProfile {r : ℕ} (κ : ℝ) (g : Fin r → ℝ) (j : ℕ) : ℝ :=
  ∑ h ∈ Finset.range j, if hh : h < r then κ - g ⟨h,hh⟩ else 0

private theorem gapProfile_eq_sum {r j : ℕ} (κ : ℝ) (g : Fin r → ℝ) (hj : j ≤ r) :
    gapProfile κ g j = ∑ h : Fin r, if h.val < j then κ-g h else 0 := by
  classical
  rw [← Finset.sum_filter]
  unfold gapProfile
  refine Finset.sum_bij (fun i hi => (⟨i,(Finset.mem_range.mp hi).trans_le hj⟩ : Fin r))
    ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩
  · intro i _ k _ h
    exact congrArg Fin.val h
  · intro i hi
    refine ⟨i.val,Finset.mem_range.mpr (Finset.mem_filter.mp hi).2,?_⟩
    exact Fin.ext rfl
  · intro i hi
    rw [dite_eq_left ((Finset.mem_range.mp hi).trans_le hj)]

private theorem sum_test_offset (m n h : ℕ) (b : ℝ) :
    (∑ j ∈ Finset.range n, if h < m+j then b else 0) =
      (n-(h+1-m) : ℕ) * b := by
  classical
  rw [← Finset.sum_filter]
  have he : (Finset.range n).filter (fun j => h < m+j) = Finset.Ico (h+1-m) n := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    omega
  rw [he, Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]

/-- Difference of the mean log-slope offsets on the two faces, expressed
as the affine functional of equation (14). -/
theorem faceAffine_eq_gapProfile_means {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (κ : ℝ) (g : Fin (m+n-1) → ℝ) :
    faceAffine m n κ g =
      (∑ j ∈ Finset.range m, gapProfile κ g j) / m -
        (∑ j ∈ Finset.range n, gapProfile κ g (m+j)) / n := by
  classical
  have H (s l : ℕ) (hs : s+l ≤ m+n) :
      ∑ j ∈ Finset.range l, gapProfile κ g (s+j) =
        ∑ h : Fin (m+n-1), (l-(h.val+1-s) : ℕ) * (κ-g h) := by
    calc
      _ = ∑ j ∈ Finset.range l, ∑ h : Fin (m+n-1),
          if h.val < s+j then κ-g h else 0 :=
        Finset.sum_congr rfl fun j hj => gapProfile_eq_sum κ g (by
          have := Finset.mem_range.mp hj
          omega)
      _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun h _ => sum_test_offset s l h (κ-g h)
  have hL := H 0 m (by omega)
  simp only [zero_add, Nat.sub_zero] at hL
  rw [hL, H m n le_rfl, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib, faceAffine]
  apply Finset.sum_congr rfl
  intro h _
  have hm0 : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  rcases lt_trichotomy (h.val+1) m with hlt | heq | hgt
  · simp only [faceWeight, ite_eq_left hlt, Nat.sub_eq_zero_of_le hlt.le, Nat.sub_zero,
      Nat.cast_sub hlt.le]
    field_simp [hm0, hn0]
    ring
  · simp [faceWeight, heq, hn0]
  · have hh : ¬ h.val+1 < m := not_lt_of_ge hgt.le
    have hh' : h.val+1 ≠ m := hgt.ne'
    have hm' : m - (h.val+1) = 0 := by omega
    have hn' : n - (h.val+1-m) = m+n-1-h.val := by have := h.isLt; omega
    simp only [faceWeight, ite_eq_right hh, ite_eq_right hh', hm', hn', Nat.cast_zero, zero_mul,
      zero_div, zero_sub]
    ring

end
end PaperIII
