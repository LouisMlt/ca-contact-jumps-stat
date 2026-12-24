module

public import PaperIII.SlabCount
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Take
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators
@[expose] public section
namespace PaperIII
noncomputable section

/-- The gap vector associated with the noninitial shifts d₁, …, dᵣ.
The initial shift d₀ is zero. -/
def shiftDifferences {r : ℕ} (d : Fin (r+1) → ℝ) : Fin (r+1) → ℝ :=
  Fin.cases (d 0) (fun j => d j.succ - d j.castSucc)

/-- The pullback of a gap normal to shift coordinates. -/
def shiftWeight {r : ℕ} (v : Fin (r+1) → ℝ) : Fin (r+1) → ℝ :=
  Fin.lastCases (v (Fin.last r)) (fun j => v j.castSucc - v j.succ)

theorem shiftWeight_eq {r : ℕ} (v d : Fin (r+1) → ℝ) :
    (∑ j, v j * shiftDifferences d j) = ∑ j, shiftWeight v j * d j := by
  calc
    _ = (∑ j, v j * d j) - ∑ j : Fin r, v j.succ * d j.castSucc := by
      rw [Fin.sum_univ_succ (fun j => v j * shiftDifferences d j),
        Fin.sum_univ_succ (fun j => v j * d j)]
      simp only [shiftDifferences, Fin.cases_zero, Fin.cases_succ, mul_sub, Finset.sum_sub_distrib]
      ring
    _ = _ := by
      rw [Fin.sum_univ_castSucc (fun j => v j * d j),
        Fin.sum_univ_castSucc (fun j => shiftWeight v j * d j)]
      simp only [shiftWeight, Fin.lastCases_last, Fin.lastCases_castSucc, sub_mul, Finset.sum_sub_distrib]
      ring

theorem shiftWeight_ne_zero {r : ℕ} {v : Fin (r+1) → ℝ} (hv : v ≠ 0) :
    shiftWeight v ≠ 0 := by
  intro he
  apply hv
  funext j
  induction j using Fin.reverseInduction with
  | last => simpa [shiftWeight] using congrFun he (Fin.last r)
  | cast j hj =>
      have h := congrFun he j.castSucc
      simpa [shiftWeight, hj] using h

/-- The complete integer shift box has at most (H+1)^r times the
one-coordinate bound inside a slab of positive dimension r+1. -/
theorem affine_shift_box_card_le {r H : ℕ} {v : Fin (r+1) → ℝ} (j : Fin (r+1))
    (hv : v j ≠ 0) {c W : ℝ} (hW : 0 ≤ W) :
    ((Finset.univ.filter (fun d : Fin (r+1) → Fin (H+1) =>
      |(∑ k, v k * (d k).val) - c| ≤ W)).card : ℝ) ≤
      ((H+1 : ℕ) : ℝ)^r * (2*W/|v j|+1) := by
  classical
  let P (d : Fin (r+1) → Fin (H+1)) := |(∑ k, v k * (d k).val) - c| ≤ W
  let T : Finset (Fin r → Fin (H+1)) := Finset.univ
  let F (d : Fin r → Fin (H+1)) : Finset ℤ :=
    ((Finset.univ : Finset (Fin (H+1))).filter (fun x => P (Fin.insertNth j x d))).image
      (fun x => (x.val : ℤ))
  let C (d : Fin r → Fin (H+1)) := c - ∑ k : Fin r, v (j.succAbove k) * (d k).val
  have hC (d : Fin r → Fin (H+1)) (_ : d ∈ T) (x : ℤ) (hx : x ∈ F d) :
      |v j * x - C d| ≤ W := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    have hh := (Finset.mem_filter.mp hy).2
    unfold P at hh
    rw [Fin.sum_univ_succAbove _ j, Fin.insertNth_apply_same] at hh
    simp only [Fin.insertNth_apply_succAbove] at hh
    convert hh using 2
    dsimp [C]
    push_cast
    ring
  have hb := affine_slab_fibers_card_le T F hv hW hC
  have ht : (T.card : ℝ) = ((H+1 : ℕ) : ℝ)^r := by simp [T]
  rw [ht] at hb
  let inj (d : Fin (r+1) → Fin (H+1)) : (Fin r → Fin (H+1)) × ℤ :=
    ⟨Fin.removeNth j d, ((d j).val : ℤ)⟩
  let emb (d : Fin (r+1) → Fin (H+1)) : Σ _ : Fin r → Fin (H+1), ℤ :=
    ⟨(inj d).1, (inj d).2⟩
  have hi : Function.Injective emb := by
    intro x y he
    have ha := congrArg (fun q : Σ _ : Fin r → Fin (H+1), ℤ => q.1) he
    have hb' := congrArg (fun q : Σ _ : Fin r → Fin (H+1), ℤ => q.2) he
    change Fin.removeNth j x = Fin.removeNth j y at ha
    change ((x j).val : ℤ) = ((y j).val : ℤ) at hb'
    have hxy : x j = y j := Fin.ext (by exact_mod_cast hb')
    have hx : x = Fin.insertNth j (x j) (Fin.removeNth j x) :=
      Fin.eq_insertNth_iff.mpr ⟨rfl,rfl⟩
    exact hx.trans (Fin.insertNth_eq_iff.mpr ⟨hxy,ha⟩)
  have hc := Finset.card_le_card_of_injOn (s := Finset.univ.filter P) (t := T.sigma F) emb
    (by
      intro d hd
      apply Finset.mem_sigma.mpr
      refine ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨d j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩⟩
      have hh := (Finset.mem_filter.mp hd).2
      have hd' : Fin.insertNth j (d j) (Fin.removeNth j d) = d :=
        Fin.insertNth_eq_iff.mpr ⟨rfl,rfl⟩
      rwa [hd']) hi.injOn
  exact (Nat.cast_le.mpr hc).trans hb

theorem gap_slab_shift_box_card_le {r H : ℕ} {v : Fin (r+1) → ℝ} (hv : v ≠ 0) :
    ∃ b : ℝ, 0 < b ∧ ∀ (c W : ℝ), 0 ≤ W →
      ((Finset.univ.filter (fun d : Fin (r+1) → Fin (H+1) =>
        |(∑ j, v j * shiftDifferences (fun k => ((d k).val : ℝ)) j) - c| ≤ W)).card : ℝ) ≤
        ((H+1 : ℕ) : ℝ)^r * (2*W/b+1) := by
  classical
  have he : ∃ j, shiftWeight v j ≠ 0 := by
    by_contra! h
    exact shiftWeight_ne_zero hv (funext h)
  obtain ⟨j,hj⟩ := he
  refine ⟨|shiftWeight v j|, abs_pos.mpr hj, fun c W hW => ?_⟩
  simpa only [shiftWeight_eq] using affine_shift_box_card_le (H := H) j hj (c := c) hW

end
end PaperIII
