module

public import BorelRenewal.Bilateral
public import BorelRenewal.MarkedWeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

open Set MeasureTheory
open scoped BigOperators

@[expose] public section

namespace BorelRenewal

noncomputable def intChordSlope (z : ℤ → ℝ) (c : ℕ → ℤ) (i : ℕ) : ℝ :=
  secant z (c i) (c (i + 1))

noncomputable def intChord (z : ℤ → ℝ) (c : ℕ → ℤ) (i : ℕ) (x : ℤ) : ℝ :=
  z (c i) + ((x : ℝ) - (c i : ℝ)) * intChordSlope z c i

theorem intChord_right (z : ℤ → ℝ) {c : ℕ → ℤ} (hc : StrictMono c) (i : ℕ) :
    intChord z c i (c (i + 1)) = z (c (i + 1)) := by
  have hp : (0 : ℝ) < (c (i + 1) : ℝ) - c i := sub_pos.mpr (by exact_mod_cast hc (Nat.lt_succ_self i))
  unfold intChord intChordSlope secant
  field_simp
  ring

/-- The cuts are contacts and every marked chord is a global support on the given domain. -/
def HullWord (z : ℤ → ℝ) (D : Set ℤ) (c : ℕ → ℤ) (k : ℕ) : Prop :=
  (∀ i ≤ k, SupportContact z D (c i)) ∧
    ∀ i < k, ∀ x ∈ D, z x ≤ intChord z c i x

noncomputable def stitchedSlope (z : ℤ → ℝ) (c : ℕ → ℤ) (k : ℕ) (L R : ℝ)
    (i : ℕ) : ℝ :=
  if i = 0 then L else if i ≤ k then intChordSlope z c (i - 1) else R

noncomputable def stitchedLine (z : ℤ → ℝ) (c : ℕ → ℤ) (k : ℕ) (L R : ℝ)
    (i : ℕ) (x : ℤ) : ℝ :=
  z (c (min (i - 1) k)) + ((x : ℝ) - (c (min (i - 1) k) : ℝ)) * stitchedSlope z c k L R i

theorem stitchedLine_zero (z : ℤ → ℝ) (c : ℕ → ℤ) (k : ℕ) (L R : ℝ) (x : ℤ) :
    stitchedLine z c k L R 0 x = z (c 0) + ((x : ℝ) - (c 0 : ℝ)) * L := by
  simp [stitchedLine, stitchedSlope]

theorem stitchedLine_last (z : ℤ → ℝ) (c : ℕ → ℤ) (k : ℕ) (L R : ℝ) (x : ℤ) :
    stitchedLine z c k L R (k + 1) x = z (c k) + ((x : ℝ) - (c k : ℝ)) * R := by
  simp [stitchedLine, stitchedSlope]

theorem stitchedLine_interior (z : ℤ → ℝ) (c : ℕ → ℤ) {k : ℕ} (L R : ℝ)
    {j : ℕ} (hj : j < k) (x : ℤ) :
    stitchedLine z c k L R (j + 1) x = intChord z c j x := by
  simp [stitchedLine, stitchedSlope, Nat.succ_le_of_lt hj, min_eq_left hj.le, intChord]

private theorem stitched_meet (z : ℤ → ℝ) {c : ℕ → ℤ} (hc : StrictMono c)
    {k : ℕ} (L R : ℝ) {j : ℕ} (hj : j ≤ k) :
    stitchedLine z c k L R j (c j) = stitchedLine z c k L R (j + 1) (c j) := by
  have hright : stitchedLine z c k L R (j + 1) (c j) = z (c j) := by
    simp [stitchedLine, min_eq_left hj]
  rw [hright]
  cases j with
  | zero => simp [stitchedLine_zero]
  | succ j =>
    rw [stitchedLine_interior _ _ _ _ (by omega : j < k)]
    exact intChord_right z hc j

private theorem stitched_line_step (z : ℤ → ℝ) {c : ℕ → ℤ} (hc : StrictMono c)
    {k : ℕ} (L R : ℝ) {j : ℕ} (hj : j ≤ k) (x : ℤ) :
    stitchedLine z c k L R (j + 1) x - stitchedLine z c k L R j x =
      ((x : ℝ) - (c j : ℝ)) * (stitchedSlope z c k L R (j + 1) - stitchedSlope z c k L R j) := by
  have he := stitched_meet z hc L R hj
  unfold stitchedLine at he ⊢
  linear_combination -he

private theorem stitched_min {z : ℤ → ℝ} {c : ℕ → ℤ} (hc : StrictMono c)
    {k : ℕ} {L R : ℝ}
    (hd : ∀ j ≤ k, stitchedSlope z c k L R (j + 1) ≤ stitchedSlope z c k L R j)
    {x : ℤ} {i j : ℕ} (hi : i ≤ k + 1) (hj : j ≤ k + 1)
    (hxL : i = 0 ∨ c (i - 1) ≤ x) (hxR : i = k + 1 ∨ x ≤ c i) :
    stitchedLine z c k L R i x ≤ stitchedLine z c k L R j x := by
  rcases le_total i j with hij | hji
  · have hall : ∀ m, i ≤ m → m ≤ k + 1 →
        stitchedLine z c k L R i x ≤ stitchedLine z c k L R m x := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ m him ih =>
        intro hm
        have hxle : x ≤ c m := by
          rcases hxR with he | hx
          · omega
          · exact hx.trans (hc.monotone him)
        have hp := mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (show (x : ℝ) ≤ c m by exact_mod_cast hxle))
          (sub_nonpos.mpr (hd m (by omega)))
        exact (ih (by omega)).trans (sub_nonneg.mp ((stitched_line_step z hc L R (by omega) x).trans_ge hp))
    exact hall j hij hj
  · have hall : ∀ m, j ≤ m → m ≤ i →
        stitchedLine z c k L R m x ≤ stitchedLine z c k L R j x := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ m _ ih =>
        intro hm
        have hxge : c m ≤ x := by
          rcases hxL with he | hx
          · omega
          · exact (hc.monotone (by omega)).trans hx
        have hp := mul_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.mpr (show (c m : ℝ) ≤ x by exact_mod_cast hxge))
          (sub_nonpos.mpr (hd m (by omega)))
        exact (sub_nonpos.mp ((stitched_line_step z hc L R (by omega) x).trans_le hp)).trans (ih (by omega))
    exact hall i hji le_rfl

private theorem cover_between {c : ℕ → ℤ} {k : ℕ} {x : ℤ}
    (h0 : c 0 < x) (hk : x < c k) :
    ∃ j < k, c j ≤ x ∧ x ≤ c (j + 1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hh : x < c k
    · obtain ⟨j, hj, hl, hr⟩ := ih hh
      exact ⟨j, by omega, hl, hr⟩
    · exact ⟨k, by omega, by omega, hk.le⟩

/-- Adjacent slope comparisons and local chord tests are sufficient to prove
global support on the whole window, including the two unmarked exteriors. -/
theorem stitch_sufficient {z : ℤ → ℝ} {D : Set ℤ} {c : ℕ → ℤ} {k : ℕ} {L R : ℝ}
    (hc : StrictMono c) (hD : ∀ i ≤ k, c i ∈ D)
    (hL : ∀ x ∈ D, x ≤ c 0 → z x ≤ z (c 0) + ((x : ℝ) - (c 0 : ℝ)) * L)
    (hR : ∀ x ∈ D, c k ≤ x → z x ≤ z (c k) + ((x : ℝ) - (c k : ℝ)) * R)
    (hlocal : ∀ j < k, ∀ x ∈ Icc (c j) (c (j + 1)), z x ≤ intChord z c j x)
    (hd : ∀ j ≤ k, stitchedSlope z c k L R (j + 1) ≤ stitchedSlope z c k L R j) :
    HullWord z D c k := by
  have hsupport (j : ℕ) (hj : j ≤ k + 1) (x : ℤ) (hx : x ∈ D) :
      z x ≤ stitchedLine z c k L R j x := by
    by_cases hl : x ≤ c 0
    · exact (by simpa only [stitchedLine_zero] using hL x hx hl :
        z x ≤ stitchedLine z c k L R 0 x).trans
          (stitched_min hc hd (by omega) hj (Or.inl rfl) (Or.inr hl))
    by_cases hr : c k ≤ x
    · exact (by simpa only [stitchedLine_last] using hR x hx hr :
        z x ≤ stitchedLine z c k L R (k + 1) x).trans
          (stitched_min hc hd le_rfl hj (Or.inr (by simpa using hr)) (Or.inl rfl))
    obtain ⟨i, hi, hxl, hxr⟩ := cover_between (lt_of_not_ge hl) (lt_of_not_ge hr)
    have h : z x ≤ stitchedLine z c k L R (i + 1) x := by
      rw [stitchedLine_interior _ _ _ _ hi]
      exact hlocal i hi x ⟨hxl, hxr⟩
    exact h.trans (stitched_min hc hd (by omega) hj (Or.inr (by simpa using hxl)) (Or.inr hxr))
  refine ⟨fun j hj => ⟨hD j hj, stitchedSlope z c k L R (j + 1), ?_⟩, ?_⟩
  · intro x hx
    simpa only [stitchedLine, Nat.add_sub_cancel, min_eq_left hj] using hsupport (j + 1) (by omega) x hx
  · intro j hj x hx
    simpa only [stitchedLine_interior _ _ _ _ hj] using hsupport (j + 1) (by omega) x hx

end BorelRenewal
