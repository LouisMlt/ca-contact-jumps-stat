module

public import BorelRenewal.Renewal
import Mathlib.Tactic.Ring

open Set MeasureTheory

@[expose] public section

namespace BorelRenewal

def shiftSample (a : ℤ) (E : ExpSample) : ExpSample := fun i => E (a + i)

theorem shiftSample_preserving (a : ℤ) :
    MeasurePreserving (shiftSample a) bilateralExp bilateralExp :=
  bilateral_read (fun i => a + i) (fun i j h => by dsimp at h; omega)

theorem bilateralPath_shift (δ : ℝ) (E : ExpSample) (a j : ℤ) :
    bilateralPath δ E (a + j) =
      bilateralPath δ (shiftSample a E) j + bilateralPath δ E a +
        (j : ℝ) * bilateralSlope δ E a := by
  let S := bilateralSlope δ E
  let Z := bilateralPath δ E
  have h := bilateral_integrated δ E
  have hr : rightIncrements (shiftSample a E) 0 = rightIncrements E a := by
    funext n
    unfold rightIncrements shiftSample
    congr 1
    omega
  have hl : leftIncrements (shiftSample a E) 0 = leftIncrements E a := by
    funext n
    unfold leftIncrements shiftSample
    congr 1
    omega
  cases j with
  | ofNat j =>
    have he := (h.2.2 (a + 1)).1
    rw [show a + 1 - 1 = a by omega] at he
    change S (a + 1) - S a = δ - E (a + 1) at he
    have hZ := (bilateral_right_geometry h a j).2
    change Z (a + (j : ℤ)) = Z a + (j : ℝ) * S (a + 1) + walkPath δ (rightIncrements E a) j at hZ
    change Z (a + (j : ℤ)) =
      ((j : ℝ) * (δ - E (a + 1)) + walkPath δ (rightIncrements (shiftSample a E) 0) j) +
        Z a + (j : ℝ) * S a
    rw [hZ, hr]
    linear_combination (j : ℝ) * he
  | negSucc j =>
    have hn : a + Int.negSucc j = a - ((j + 1 : ℕ) : ℤ) := by
      rw [Int.negSucc_eq]
      omega
    have hZ := (bilateral_left_geometry h a (j + 1)).2
    change Z (a - ((j + 1 : ℕ) : ℤ)) =
        Z a + ((j + 1 : ℕ) : ℝ) * (-S a) + walkPath δ (leftIncrements E a) (j + 1) at hZ
    change Z (a + Int.negSucc j) =
      walkPath δ (leftIncrements (shiftSample a E) 0) (j + 1) + Z a +
        (Int.negSucc j : ℝ) * S a
    rw [hn, hZ, hl, Int.negSucc_eq]
    push_cast
    ring

theorem supportContact_translate (z : ℤ → ℝ) (a b : ℤ) :
    SupportContact (fun i => z (a + i)) univ b ↔ SupportContact z univ (a + b) := by
  constructor
  · rintro ⟨_, s, hs⟩
    refine ⟨mem_univ _, s, fun j _ => ?_⟩
    have h := hs (j - a) (mem_univ _)
    dsimp only at h
    have he : a + (j - a) = j := by omega
    rw [he] at h
    push_cast at h ⊢
    linarith only [h, show ((j : ℝ) - a - b) * s = ((j : ℝ) - (a + b)) * s by ring]
  · rintro ⟨_, s, hs⟩
    refine ⟨mem_univ _, s, fun j _ => ?_⟩
    have h := hs (a + j) (mem_univ _)
    push_cast at h
    linarith only [h, show ((a : ℝ) + j - (a + b)) * s = ((j : ℝ) - b) * s by ring]

theorem shiftSample_contact_iff (δ : ℝ) (E : ExpSample) (a b : ℤ) :
    shiftSample a E ∈ globalContactEvent δ b ↔ E ∈ globalContactEvent δ (a + b) := by
  change SupportContact (bilateralPath δ (shiftSample a E)) univ b ↔
    SupportContact (bilateralPath δ E) univ (a + b)
  rw [← supportContact_translate _ a b]
  have h : (fun j => bilateralPath δ E (a + j)) = fun j =>
      bilateralPath δ (shiftSample a E) j + bilateralPath δ E a + bilateralSlope δ E a * (j : ℝ) := by
    funext j
    rw [bilateralPath_shift, mul_comm (bilateralSlope δ E a)]
  rw [h, supportContact_affine]

noncomputable def contactField (δ : ℝ) (E : ExpSample) (j : ℤ) : Bool := by
  classical
  exact decide (E ∈ globalContactEvent δ j)

theorem measurable_contactField (δ : ℝ) : Measurable (contactField δ) := by
  classical
  apply measurable_pi_iff.2
  intro j
  apply measurable_to_countable'
  intro b
  cases b with
  | false =>
    have he : (fun E => contactField δ E j) ⁻¹' {false} = (globalContactEvent δ j)ᶜ := by
      ext E
      simp [contactField]
    rw [he]
    exact (measurableSet_globalContactEvent δ j).compl
  | true =>
    have he : (fun E => contactField δ E j) ⁻¹' {true} = globalContactEvent δ j := by
      ext E
      simp [contactField]
    rw [he]
    exact measurableSet_globalContactEvent δ j

/-- The full bilateral contact indicator field is stationary. -/
theorem contactField_stationary (δ : ℝ) (a : ℤ) :
    bilateralExp.map (fun E j => contactField δ E (a + j)) =
      bilateralExp.map (contactField δ) := by
  classical
  have h : (fun E j => contactField δ E (a + j)) = contactField δ ∘ shiftSample a := by
    funext E j
    change decide (E ∈ globalContactEvent δ (a + j)) =
      decide (shiftSample a E ∈ globalContactEvent δ j)
    by_cases h : E ∈ globalContactEvent δ (a + j) <;> simp [h, shiftSample_contact_iff]
  rw [h, ← Measure.map_map (measurable_contactField δ) (shiftSample_preserving a).measurable,
    (shiftSample_preserving a).map_eq]

end BorelRenewal
