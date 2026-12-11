module

public import BorelRenewal.CylinderLaw
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

@[expose] public section

namespace BorelRenewal

def NoCollinearTriples (z : ℤ → ℝ) : Prop :=
  ∀ a b c : ℤ, a < b → b < c → secant z b a ≠ secant z b c

theorem exp_one_noAtom (x : ℝ) : expMeasure 1 {x} = 0 := by
  rw [expMeasure_one_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _ (measure_singleton x)

private theorem bilateral_collinear_null (δ : ℝ) {a b c : ℤ} (ha : a < b) (hc : b < c) :
    bilateralExp {E | secant (bilateralPath δ E) b a = secant (bilateralPath δ E) b c} = 0 := by
  let u := (b - a).toNat
  let v := (c - b).toNat
  let Q := u + v
  let cut (i : ℕ) := b + (i : ℤ)
  let n : Fin 0 → ℕ := Fin.elim0
  have hmono : StrictMono cut := fun i j h => by dsimp [cut]; omega
  have hu0 : 0 < u := by dsimp [u]; omega
  have hv0 : 0 < v := by dsimp [v]; omega
  have hul : a = b - (u : ℤ) := by dsimp [u]; omega
  have hvl : c = b + (v : ℤ) := by dsimp [v]; omega
  let f (x : Chart Q × Chart Q) :=
    δ + finitePath δ x.1 u / (u : ℝ) + finitePath δ x.2 v / (v : ℝ)
  let T : Set ((Chart Q × Chart Q) × (MarkedBlocks n × Chart 1)) := {x | x.2.2 0 = f x.1}
  have hf : Measurable f := by
    dsimp [f]
    fun_prop
  have hT : MeasurableSet T := measurableSet_eq_fun (by fun_prop) (hf.comp measurable_fst)
  have hm := windowRead_measurePreserving n hmono (fun i => i.elim0) Q
  have hpre : {E | secant (bilateralPath δ E) b a = secant (bilateralPath δ E) b c} =
      windowRead n cut Q ⁻¹' T := by
    ext E
    let S := bilateralSlope δ E
    let Z := bilateralPath δ E
    have h := bilateral_integrated δ E
    have hs := (h.2.2 (b + 1)).1
    have hs' : b + 1 - 1 = b := by omega
    rw [hs'] at hs
    have hL := (bilateral_left_geometry h b u).2
    have hR := (bilateral_right_geometry h b v).2
    rw [(walk_restrict δ _ Q).2 u (by dsimp [Q]; omega)] at hL
    rw [(walk_restrict δ _ Q).2 v (by dsimp [Q]; omega)] at hR
    have hL' : secant Z b a =
        S b - finitePath δ (leftChart E b Q) u / (u : ℝ) := by
      unfold secant
      rw [hul]
      change Z (b - (u : ℤ)) = Z b + (u : ℝ) * (-S b) +
        finitePath δ (leftChart E b Q) u at hL
      rw [hL]
      push_cast
      field_simp [show (u : ℝ) ≠ 0 by positivity]
      ring
    have hR' : secant Z b c =
        S (b + 1) + finitePath δ (rightChart E b Q) v / (v : ℝ) := by
      unfold secant
      rw [hvl]
      change Z (b + (v : ℤ)) = Z b + (v : ℝ) * S (b + 1) +
        finitePath δ (rightChart E b Q) v at hR
      rw [hR]
      push_cast
      field_simp [show (v : ℝ) ≠ 0 by positivity]
      ring
    simp only [T, Set.mem_preimage, Set.mem_ofPred_eq, windowRead, markedCuts, f, cut, Fin.val_zero, Nat.cast_zero, add_zero]
    change secant Z b a = secant Z b c ↔ E (b + 1) =
      δ + finitePath δ (leftChart E b Q) u / (u : ℝ) +
        finitePath δ (rightChart E b Q) v / (v : ℝ)
    rw [hL', hR']
    constructor <;> intro he <;> linarith only [he, hs]
  let : IsProbabilityMeasure (markedInput n) := by unfold markedInput; infer_instance
  rw [hpre, hm.measure_preimage hT.nullMeasurableSet, Measure.prod_apply hT]
  have hsection (x : Chart Q × Chart Q) : markedInput n (Prod.mk x ⁻¹' T) = 0 := by
    have he : Prod.mk x ⁻¹' T =
        (univ : Set (MarkedBlocks n)) ×ˢ ((fun y : Chart 1 => y 0) ⁻¹' {f x}) := by
      ext y
      simp [T]
    let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
    rw [he, markedInput, Measure.prod_prod, iidExp,
      ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton _),
      Measure.pi_map_eval]
    simp [exp_one_noAtom]
  simp_rw [hsection, lintegral_zero]

theorem bilateralPath_ae_noCollinear (δ : ℝ) :
    ∀ᵐ E ∂bilateralExp, NoCollinearTriples (bilateralPath δ E) := by
  unfold NoCollinearTriples
  rw [ae_all_iff]
  intro a
  rw [ae_all_iff]
  intro b
  rw [ae_all_iff]
  intro c
  by_cases hab : a < b
  · by_cases hbc : b < c
    · simpa [hab, hbc, ae_iff] using bilateral_collinear_null δ hab hbc
    · simp [hbc]
  · simp [hab]

end BorelRenewal
