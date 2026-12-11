module

public import CAFrequency.HullMargins
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

open Set

namespace CAFrequency

noncomputable section

def localLeftSecantInf (x y : ℕ → ℝ) (R i : ℕ) : ℝ :=
  sInf ((fun j => secant x y j i) '' Ico (i - (R + 1)) i)

def localRightSecantSup (x y : ℕ → ℝ) (R i : ℕ) : ℝ :=
  sSup (secant x y i '' Ioc i (i + R + 1))

/-- Restrict both sides to at most `R+1` vertices and use the same vertex
weight as for the global supporting margin. -/
def localSignedSupportingMargin (x y : ℕ → ℝ) (R i : ℕ) : ℝ :=
  (i : ℝ) * (Real.log (localLeftSecantInf x y R i) - Real.log (localRightSecantSup x y R i))

private theorem previous_mem_leftWindow (R i : ℕ) : i ∈ Ico (i + 1 - (R + 1)) (i + 1) :=
  ⟨by omega, Nat.lt_succ_self _⟩

private theorem next_mem_rightWindow (R i : ℕ) : i + 1 ∈ Ioc i (i + R + 1) :=
  ⟨Nat.lt_succ_self _, by omega⟩

theorem localLeftSecantInf_pos {x y : ℕ → ℝ} (hx : StrictMono x) (hy : StrictMono y)
    (R i : ℕ) : 0 < localLeftSecantInf x y R (i + 1) :=
  sInf_leftSecants_pos hx hy (finite_Ico _ _) ⟨i, previous_mem_leftWindow R i⟩
    (fun _ hj => hj.2)

theorem localRightSecantSup_pos {x y : ℕ → ℝ} (hx : StrictMono x) (hy : StrictMono y)
    (R i : ℕ) : 0 < localRightSecantSup x y R i :=
  (secant_pos hx hy (Nat.lt_succ_self i)).trans_le
    (le_csSup ((finite_Ioc i (i + R + 1)).image (secant x y i)).bddAbove
      ⟨i + 1, next_mem_rightWindow R i, rfl⟩)

theorem leftSecantInf_le_local (x y : ℕ → ℝ) (R i : ℕ) :
    leftSecantInf x y (i + 1) ≤ localLeftSecantInf x y R (i + 1) := by
  refine le_csInf ?_ ?_
  · exact ⟨_, i, previous_mem_leftWindow R i, rfl⟩
  · rintro _ ⟨j, hj, rfl⟩
    exact csInf_le (leftSecants_finite x y _).bddBelow ⟨j, hj.2, rfl⟩

theorem localRightSecantSup_le_global (x y : ℕ → ℝ) (R i : ℕ)
    (hb : BddAbove (secant x y i '' Ioi i)) : localRightSecantSup x y R i ≤ rightSecantSup x y i := by
  refine csSup_le ?_ ?_
  · exact ⟨_, i + 1, next_mem_rightWindow R i, rfl⟩
  · rintro _ ⟨j, hj, rfl⟩
    exact le_csSup hb ⟨j, hj.1, rfl⟩

theorem isContact_iff_secantExtrema {x y : ℕ → ℝ} (hx : StrictMono x) (hy : StrictMono y)
    (i : ℕ) (hb : BddAbove (secant x y (i + 1) '' Ioi (i + 1))) :
    IsContact x y (i + 1) ↔ rightSecantSup x y (i + 1) ≤ leftSecantInf x y (i + 1) := by
  constructor
  · rintro ⟨s, hs⟩
    have h := (supports_iff_secants hx _ _).mp hs
    have hsL : s ≤ leftSecantInf x y (i + 1) := by
      refine le_csInf ?_ ?_
      · exact ⟨_, i, Nat.lt_succ_self _, rfl⟩
      · rintro _ ⟨j, hj, rfl⟩
        exact h.2.1 j hj
    apply le_trans _ hsL
    refine csSup_le ?_ ?_
    · exact ⟨_, i + 2, Nat.lt_succ_self _, rfl⟩
    · rintro _ ⟨j, hj, rfl⟩
      exact h.2.2 j hj
  · intro h
    refine ⟨_, (supports_iff_secants hx _ _).mpr ⟨(rightSecantSup_pos hx hy hb).le, ?_, ?_⟩⟩
    · intro j hj
      exact h.trans (csInf_le (leftSecants_finite x y _).bddBelow ⟨j, hj, rfl⟩)
    · intro j hj
      exact le_csSup hb ⟨j, hj, rfl⟩

theorem supportingMargin_eq_zero_of_notContact {x y : ℕ → ℝ} (hx : StrictMono x)
    (hy : StrictMono y) (i : ℕ) (hb : BddAbove (secant x y (i + 1) '' Ioi (i + 1)))
    (hn : ¬ IsContact x y (i + 1)) : supportingMargin x y (i + 1) = 0 := by
  have horder := lt_of_not_ge (fun h => hn ((isContact_iff_secantExtrema hx hy i hb).mpr h))
  have hlog := Real.log_le_log (leftSecantInf_pos hx hy (Nat.succ_pos i)) horder.le
  simp [supportingMargin, max_eq_right (sub_nonpos.mpr hlog)]

theorem localSignedSupportingMargin_nonneg_of_contact {x y : ℕ → ℝ} (hx : StrictMono x)
    (hy : StrictMono y) (R i : ℕ) (h : IsContact x y (i + 1)) :
    0 ≤ localSignedSupportingMargin x y R (i + 1) := by
  have hb := rightSecants_bddAbove_of_contact hx h (i + 1)
  have horder := ((localRightSecantSup_le_global x y R (i + 1) hb).trans
    ((isContact_iff_secantExtrema hx hy i hb).mp h)).trans (leftSecantInf_le_local x y R i)
  exact mul_nonneg (by positivity)
    (sub_nonneg.mpr (Real.log_le_log (localRightSecantSup_pos hx hy R (i + 1)) horder))

theorem supportingMargin_le_local {x y : ℕ → ℝ} (hx : StrictMono x) (hy : StrictMono y)
    (R i : ℕ) (hb : BddAbove (secant x y (i + 1) '' Ioi (i + 1))) :
    supportingMargin x y (i + 1) ≤ max (localSignedSupportingMargin x y R (i + 1)) 0 := by
  rw [supportingMargin, mul_max_of_nonneg _ _ (show 0 ≤ ((i + 1 : ℕ) : ℝ) by positivity), mul_zero]
  apply max_le_max _ le_rfl
  exact mul_le_mul_of_nonneg_left (sub_le_sub
    (Real.log_le_log (leftSecantInf_pos hx hy (Nat.succ_pos i)) (leftSecantInf_le_local x y R i))
    (Real.log_le_log (localRightSecantSup_pos hx hy R (i + 1))
      (localRightSecantSup_le_global x y R (i + 1) hb))) (by positivity)

theorem positive_local_margin_le_adjacent {x y : ℕ → ℝ} (hx : StrictMono x)
    (hy : StrictMono y) (R i : ℕ) :
    max (localSignedSupportingMargin x y R (i + 1)) 0 ≤ ((i + 1 : ℕ) : ℝ) *
      max (Real.log (edgeSlope x y i) - Real.log (edgeSlope x y (i + 1))) 0 := by
  have hL : localLeftSecantInf x y R (i + 1) ≤ edgeSlope x y i :=
    csInf_le ((finite_Ico _ _).image (fun j => secant x y j (i + 1))).bddBelow
      ⟨i, previous_mem_leftWindow R i, rfl⟩
  have hR : edgeSlope x y (i + 1) ≤ localRightSecantSup x y R (i + 1) :=
    le_csSup ((finite_Ioc _ _).image (secant x y (i + 1))).bddAbove
      ⟨i + 2, next_mem_rightWindow R (i + 1), rfl⟩
  rw [mul_max_of_nonneg _ _ (show 0 ≤ ((i + 1 : ℕ) : ℝ) by positivity), mul_zero]
  apply max_le_max _ le_rfl
  exact mul_le_mul_of_nonneg_left (sub_le_sub
    (Real.log_le_log (localLeftSecantInf_pos hx hy R i) hL)
    (Real.log_le_log (secant_pos hx hy (Nat.lt_succ_self (i + 1))) hR)) (by positivity)

end

end CAFrequency
