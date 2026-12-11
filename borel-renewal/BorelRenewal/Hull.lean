module

public import BorelRenewal.Green
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Global support uses comparisons with every point of the specified domain.
The finite model integrates its slope walk before testing the endpoint chord. -/

open Set

@[expose] public section

namespace BorelRenewal

/-- A point of the data lying on an affine majorant of all data in the domain. -/
def SupportContact (z : ℤ → ℝ) (domain : Set ℤ) (k : ℤ) : Prop :=
  k ∈ domain ∧ ∃ s : ℝ, ∀ j ∈ domain, z j ≤ z k + ((j : ℝ) - k) * s

noncomputable def secant (z : ℤ → ℝ) (k j : ℤ) : ℝ :=
  (z j - z k) / ((j : ℝ) - k)

theorem supportContact_iff_secants (z : ℤ → ℝ) (domain : Set ℤ) (k : ℤ)
    (hk : k ∈ domain) (hl : ∃ i ∈ domain, i < k) (hr : ∃ j ∈ domain, k < j) :
    SupportContact z domain k ↔
      ∀ i ∈ domain, ∀ j ∈ domain, i < k → k < j → secant z k j ≤ secant z k i := by
  have right_iff (j : ℤ) (hj : k < j) (s : ℝ) :
      secant z k j ≤ s ↔ z j ≤ z k + ((j : ℝ) - k) * s := by
    have h : 0 < (j : ℝ) - k := sub_pos.mpr (by exact_mod_cast hj)
    rw [secant, div_le_iff₀ h]
    rw [mul_comm s ((j : ℝ) - k)]
    constructor <;> intro hle <;> linarith only [hle]
  have left_iff (i : ℤ) (hi : i < k) (s : ℝ) :
      s ≤ secant z k i ↔ z i ≤ z k + ((i : ℝ) - k) * s := by
    have h : (i : ℝ) - k < 0 := sub_neg.mpr (by exact_mod_cast hi)
    rw [secant, le_div_iff_of_neg h]
    rw [mul_comm s ((i : ℝ) - k)]
    constructor <;> intro hle <;> linarith only [hle]
  constructor
  · rintro ⟨_, s, hs⟩ i hi j hj hik hkj
    exact ((right_iff j hkj s).2 (hs j hj)).trans ((left_iff i hik s).2 (hs i hi))
  · intro h
    let r := secant z k '' {j ∈ domain | k < j}
    obtain ⟨left, hleft, hleftk⟩ := hl
    obtain ⟨right, hright, hrightk⟩ := hr
    have hne : r.Nonempty := ⟨secant z k right, ⟨right, ⟨hright, hrightk⟩, rfl⟩⟩
    have hbdd : BddAbove r := by
      refine ⟨secant z k left, ?_⟩
      rintro _ ⟨j, ⟨hj, hkj⟩, rfl⟩
      exact h left hleft j hj hleftk hkj
    refine ⟨hk, sSup r, fun j hj => ?_⟩
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · apply (left_iff j hlt _).1
      apply csSup_le hne
      rintro _ ⟨i, ⟨hi, hki⟩, rfl⟩
      exact h j hj i hi hlt hki
    · simp
    · exact (right_iff j hgt _).1 (le_csSup hbdd ⟨j, ⟨hj, hgt⟩, rfl⟩)

theorem supportContact_mono_domain {z : ℤ → ℝ} {A B : Set ℤ} {k : ℤ}
    (hk : k ∈ A) (hAB : A ⊆ B) (h : SupportContact z B k) : SupportContact z A k :=
  ⟨hk, h.2.imp fun _ hs j hj => hs j (hAB hj)⟩

/-- Global membership is exactly membership in every centered finite window. -/
theorem supportContact_univ_iff_windows (z : ℤ → ℝ) (k : ℤ) :
    SupportContact z univ k ↔
      ∀ R : ℕ, SupportContact z (Icc (k - R) (k + R)) k := by
  constructor
  · intro h R
    have hR : 0 ≤ (R : ℤ) := by positivity
    exact supportContact_mono_domain ⟨by omega, by omega⟩ (subset_univ _) h
  · intro h
    rw [supportContact_iff_secants z univ k (mem_univ _)
      ⟨k - 1, mem_univ _, by omega⟩ ⟨k + 1, mem_univ _, by omega⟩]
    intro i _ j _ hi hj
    let q : ℕ := (k - i).toNat + (j - k).toNat
    have hleft : i ∈ Icc (k - (q : ℤ)) (k + q) := by
      change k - (q : ℤ) ≤ i ∧ i ≤ k + q
      dsimp [q]
      omega
    have hright : j ∈ Icc (k - (q : ℤ)) (k + q) := by
      change k - (q : ℤ) ≤ j ∧ j ≤ k + q
      dsimp [q]
      omega
    exact (supportContact_iff_secants z _ k (h q).1 ⟨i, hleft, hi⟩
      ⟨j, hright, hj⟩).1 (h q) i hleft j hright hi hj

theorem supportContact_eventually_stabilizes (z : ℤ → ℝ) (k : ℤ) :
    ∃ R : ℕ, ∀ Q ≥ R,
      (SupportContact z (Icc (k - Q) (k + Q)) k ↔ SupportContact z univ k) := by
  classical
  by_cases h : SupportContact z univ k
  · exact ⟨0, fun Q _ => iff_of_true ((supportContact_univ_iff_windows z k).1 h Q) h⟩
  · have hex : ∃ R : ℕ, ¬ SupportContact z (Icc (k - R) (k + R)) k := by
      simpa only [supportContact_univ_iff_windows, not_forall] using h
    obtain ⟨R, hR⟩ := hex
    refine ⟨R, fun Q hQ => iff_of_false (fun hwin => hR ?_) h⟩
    have hr : 0 ≤ (R : ℤ) := by positivity
    have hrq : (R : ℤ) ≤ (Q : ℤ) := by exact_mod_cast hQ
    exact supportContact_mono_domain ⟨by omega, by omega⟩
      (Icc_subset_Icc (by omega) (by omega)) hwin

theorem supportContact_affine (z : ℤ → ℝ) (D : Set ℤ) (k : ℤ) (a b : ℝ) :
    SupportContact (fun j => z j + a + b * (j : ℝ)) D k ↔ SupportContact z D k := by
  constructor
  · rintro ⟨hk, s, hs⟩
    refine ⟨hk, s - b, fun j hj => ?_⟩
    have h := hs j hj
    dsimp at h
    linarith only [h, show ((j : ℝ) - k) * (s - b) =
      ((j : ℝ) - k) * s - b * (j : ℝ) + b * (k : ℝ) by ring]
  · rintro ⟨hk, s, hs⟩
    refine ⟨hk, s + b, fun j hj => ?_⟩
    have h := hs j hj
    dsimp
    linarith only [h, show ((j : ℝ) - k) * (s + b) =
      ((j : ℝ) - k) * s + b * (j : ℝ) - b * (k : ℝ) by ring]

def finiteSlope {n : ℕ} (δ : ℝ) (u : Chart n) : ℕ → ℝ
  | 0 => 0
  | k + 1 => finiteSlope δ u k + δ - (if hk : k < n then u ⟨k, hk⟩ else 0)

def finitePath {n : ℕ} (δ : ℝ) (u : Chart n) : ℕ → ℝ
  | 0 => 0
  | k + 1 => finitePath δ u k + finiteSlope δ u k

noncomputable def meanSlope {n : ℕ} (δ : ℝ) (u : Chart n) : ℝ :=
  finitePath δ u (n + 1) / (n + 1 : ℕ)

theorem finite_chordResidual {n : ℕ} (δ : ℝ) (u : Chart n) (i : Fin n) :
    finitePath δ u (i.val + 1) - ((i.val + 1 : ℕ) : ℝ) * meanSlope δ u =
      chordResidual δ u (i.val + 1) := by
  let f : ℕ → ℝ := fun k => finitePath δ u k - (k : ℝ) * meanSlope δ u
  have hf0 : f 0 = 0 := by simp [f, finitePath]
  have hfn : f (n + 1) = 0 := by
    dsimp [f, meanSlope]
    field_simp [show ((n + 1 : ℕ) : ℝ) ≠ 0 by positivity]
    ring
  have hd (j : Fin n) : 2 * f (j.val + 1) - f j.val - f (j.val + 2) = u j - δ := by
    have hs : finiteSlope δ u (j.val + 1) = finiteSlope δ u j.val + δ - u j := by
      rw [finiteSlope, dite_eq_left j.isLt]
    dsimp [f]
    have hp : finitePath δ u (j.val + 2) =
        finitePath δ u (j.val + 1) + finiteSlope δ u (j.val + 1) := rfl
    have hp' : finitePath δ u (j.val + 1) = finitePath δ u j.val + finiteSlope δ u j.val := rfl
    rw [hp, hs, hp']
    push_cast
    ring
  have h : (fun j : Fin n => f (j.val + 1)) =
      fun j => chordResidual δ u (j.val + 1) := by
    apply slopeMap_injective n
    funext j
    change lap (anchored (fun j : Fin n => f (j.val + 1))) j.castSucc =
      lap (anchored (fun j : Fin n => chordResidual δ u (j.val + 1))) j.castSucc
    rw [lap_anchored_of_path _ hf0 hfn,
      lap_anchored_of_path _ (chordResidual_zero _ _) (chordResidual_end _ _),
      hd, chordResidual_diff]
  exact congrFun h i

/-- The endpoint chord is the least majorant if it dominates every interior datum. -/
def chordDominates {n : ℕ} (δ : ℝ) (u : Chart n) : Prop :=
  ∀ j : Fin n, finitePath δ u (j.val + 1) ≤ ((j.val + 1 : ℕ) : ℝ) * meanSlope δ u

theorem residualPolytope_iff_chordDominates {n : ℕ} (δ : ℝ) (u : Chart n) :
    u ∈ residualPolytope n δ ↔ (∀ j, 0 ≤ u j) ∧ chordDominates δ u := by
  change ((∀ j, 0 ≤ u j) ∧ ∀ j : Fin n, chordResidual δ u (j.val + 1) ≤ 0) ↔ _
  simp only [chordDominates, ← finite_chordResidual, sub_nonpos]

end BorelRenewal
