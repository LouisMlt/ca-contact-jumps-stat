module

public import BorelRenewal.Model
public import BorelRenewal.GlobalHull
public import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

open Set MeasureTheory ProbabilityTheory

@[expose] public section

namespace BorelRenewal

abbrev ExpSample := ℤ → ℝ

noncomputable def bilateralExp : Measure ExpSample :=
  Measure.infinitePi fun _ => expMeasure 1

instance : IsProbabilityMeasure bilateralExp := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  unfold bilateralExp
  infer_instance

theorem bilateral_read {ι : Type*} (f : ι → ℤ) (hf : Function.Injective f) :
    MeasurePreserving (fun E : ExpSample => fun i => E (f i)) bilateralExp
      (Measure.infinitePi fun _ => expMeasure 1) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  exact ⟨measurable_pi_iff.mpr fun _ => measurable_pi_apply _,
    Measure.map_infinitePi_infinitePi_of_inj hf⟩

theorem bilateralExp_ae_nonnegative :
    ∀ᵐ E ∂bilateralExp, ∀ i : ℤ, 0 ≤ E i := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [ae_all_iff]
  intro i
  rw [ae_iff]
  have he : {E : ExpSample | ¬ 0 ≤ E i} = (fun E => E i) ⁻¹' Iio 0 := by
    ext E
    exact not_le
  rw [he]
  unfold bilateralExp
  rw [← Measure.map_apply (measurable_pi_apply i) measurableSet_Iio, Measure.infinitePi_map_eval,
    expMeasure_one_eq_withDensity, withDensity_apply _ measurableSet_Iio,
    lintegral_exponentialPDF_of_nonpos le_rfl]

/-- The elementary slope walk with its initial slope pinned to zero. -/
def walkSlope (δ : ℝ) (u : ℕ → ℝ) : ℕ → ℝ :=
  Nat.rec 0 (fun t ih => ih + δ - u t)

def walkPath (δ : ℝ) (u : ℕ → ℝ) : ℕ → ℝ :=
  Nat.rec 0 (fun t ih => ih + walkSlope δ u t)

theorem walkSlope_succ (δ : ℝ) (u : ℕ → ℝ) (t : ℕ) :
    walkSlope δ u (t + 1) = walkSlope δ u t + δ - u t := rfl

theorem walkPath_succ (δ : ℝ) (u : ℕ → ℝ) (t : ℕ) :
    walkPath δ u (t + 1) = walkPath δ u t + walkSlope δ u t := rfl

def leftIncrements (E : ExpSample) (c : ℤ) (t : ℕ) : ℝ := E (c - t)
def rightIncrements (E : ExpSample) (c : ℤ) (t : ℕ) : ℝ := E (c + 2 + t)

def bilateralSlope (δ : ℝ) (E : ExpSample) : ℤ → ℝ
  | .ofNat 0 => 0
  | .ofNat (t + 1) => δ - E 1 + walkSlope δ (rightIncrements E 0) t
  | .negSucc t => -walkSlope δ (leftIncrements E 0) (t + 1)

def bilateralPath (δ : ℝ) (E : ExpSample) : ℤ → ℝ
  | .ofNat t => (t : ℝ) * (δ - E 1) + walkPath δ (rightIncrements E 0) t
  | .negSucc t => walkPath δ (leftIncrements E 0) (t + 1)

theorem bilateral_integrated (δ : ℝ) (E : ExpSample) :
    BilateralIntegratedWalk δ E (bilateralSlope δ E) (bilateralPath δ E) := by
  refine ⟨rfl, by simp [bilateralPath, walkPath], ?_⟩
  intro i
  cases i with
  | ofNat t =>
    cases t with
    | zero =>
      change 0 - -walkSlope δ (leftIncrements E 0) 1 = δ - E 0 ∧
        bilateralPath δ E 0 - walkPath δ (leftIncrements E 0) 1 = 0
      simp [walkPath, walkSlope, leftIncrements, bilateralPath]
    | succ t =>
      have he : ((t + 1 : ℕ) : ℤ) - 1 = (t : ℤ) := by omega
      change _ - bilateralSlope δ E (((t + 1 : ℕ) : ℤ) - 1) = _ ∧
        _ - bilateralPath δ E (((t + 1 : ℕ) : ℤ) - 1) = _
      rw [he]
      constructor
      · cases t with
        | zero => simp [bilateralSlope, walkSlope]
        | succ t =>
          change δ - E 1 + walkSlope δ (rightIncrements E 0) (t + 1) -
            (δ - E 1 + walkSlope δ (rightIncrements E 0) t) = δ - E ((t + 2 : ℕ) : ℤ)
          rw [walkSlope_succ]
          have hi : (0 : ℤ) + 2 + (t : ℤ) = ((t + 2 : ℕ) : ℤ) := by omega
          rw [rightIncrements, hi]
          ring
      · change ((t + 1 : ℕ) : ℝ) * (δ - E 1) + walkPath δ (rightIncrements E 0) (t + 1) -
          ((t : ℝ) * (δ - E 1) + walkPath δ (rightIncrements E 0) t) =
            δ - E 1 + walkSlope δ (rightIncrements E 0) t
        rw [walkPath_succ, Nat.cast_succ]
        ring
  | negSucc t =>
    have he : Int.negSucc t - 1 = Int.negSucc (t + 1) := by
      simp only [Int.negSucc_eq]
      omega
    rw [he]
    constructor
    · change -walkSlope δ (leftIncrements E 0) (t + 1) -
        -walkSlope δ (leftIncrements E 0) (t + 2) = δ - E (Int.negSucc t)
      rw [show walkSlope δ (leftIncrements E 0) (t + 2) =
        walkSlope δ (leftIncrements E 0) (t + 1) + δ - leftIncrements E 0 (t + 1) from rfl, leftIncrements]
      have hi : (0 : ℤ) - ((t + 1 : ℕ) : ℤ) = Int.negSucc t := by
        simp [Int.negSucc_eq]
      rw [hi]
      ring
    · change walkPath δ (leftIncrements E 0) (t + 1) -
          walkPath δ (leftIncrements E 0) (t + 2) =
        -walkSlope δ (leftIncrements E 0) (t + 1)
      rw [show walkPath δ (leftIncrements E 0) (t + 2) =
        walkPath δ (leftIncrements E 0) (t + 1) + walkSlope δ (leftIncrements E 0) (t + 1) from rfl]
      ring

theorem bilateral_right_geometry {δ : ℝ} {E : ExpSample} {S Z : ℤ → ℝ}
    (h : BilateralIntegratedWalk δ E S Z) (c : ℤ) (t : ℕ) :
    S (c + 1 + t) = S (c + 1) + walkSlope δ (rightIncrements E c) t ∧
    Z (c + t) = Z c + (t : ℝ) * S (c + 1) + walkPath δ (rightIncrements E c) t := by
  induction t with
  | zero => simp [walkSlope, walkPath]
  | succ t ih =>
    have hs := (h.2.2 (c + 1 + (t + 1 : ℕ))).1
    have hz := (h.2.2 (c + (t + 1 : ℕ))).2
    have hs' : c + 1 + ((t + 1 : ℕ) : ℤ) - 1 = c + 1 + (t : ℤ) := by omega
    have hz' : c + ((t + 1 : ℕ) : ℤ) - 1 = c + (t : ℤ) := by omega
    have hsIdx : c + 1 + ((t + 1 : ℕ) : ℤ) = c + 2 + (t : ℤ) := by omega
    have hzIdx : c + ((t + 1 : ℕ) : ℤ) = c + 1 + (t : ℤ) := by omega
    rw [hs', ih.1, hsIdx] at hs
    rw [hz', ih.2, hzIdx, ih.1] at hz
    constructor
    · rw [hsIdx, walkSlope_succ, rightIncrements]
      linarith only [hs]
    · rw [hzIdx, walkPath_succ, Nat.cast_succ]
      linarith only [hz, show ((t : ℝ) + 1) * S (c + 1) =
        (t : ℝ) * S (c + 1) + S (c + 1) by ring]

theorem bilateral_left_geometry {δ : ℝ} {E : ExpSample} {S Z : ℤ → ℝ}
    (h : BilateralIntegratedWalk δ E S Z) (c : ℤ) (t : ℕ) :
    -S (c - t) = -S c + walkSlope δ (leftIncrements E c) t ∧
    Z (c - t) = Z c + (t : ℝ) * (-S c) + walkPath δ (leftIncrements E c) t := by
  induction t with
  | zero => simp [walkSlope, walkPath]
  | succ t ih =>
    have hs := (h.2.2 (c - (t : ℤ))).1
    have hz := (h.2.2 (c - (t : ℤ))).2
    have hi : c - (t : ℤ) - 1 = c - ((t + 1 : ℕ) : ℤ) := by omega
    rw [hi] at hs hz
    constructor
    · rw [walkSlope_succ, leftIncrements]
      linarith only [hs, ih.1]
    · rw [walkPath_succ]
      linarith only [hz, ih.1, ih.2, show ((t + 1 : ℕ) : ℝ) * (-S c) =
        (t : ℝ) * (-S c) - S c by push_cast; ring]

theorem walk_restrict (δ : ℝ) (e : ℕ → ℝ) (n : ℕ) :
    let u : Chart n := fun i => e i.val
    (∀ t ≤ n, walkSlope δ e t = finiteSlope δ u t) ∧
      ∀ t ≤ n + 1, walkPath δ e t = finitePath δ u t := by
  let u : Chart n := fun i => e i.val
  have hs : ∀ t ≤ n, walkSlope δ e t = finiteSlope δ u t := by
    intro t
    induction t with
    | zero => intro; rfl
    | succ t ih =>
      intro ht
      rw [walkSlope_succ, finiteSlope, dite_eq_left (show t < n by omega), ih (by omega)]
  refine ⟨hs, ?_⟩
  intro t
  induction t with
  | zero => intro; rfl
  | succ t ih =>
    intro ht
    rw [walkPath_succ, finitePath, ih (by omega), hs t (by omega)]

@[fun_prop] theorem measurable_bilateralPath (δ : ℝ) (c : ℤ) :
    Measurable (fun E : ExpSample => bilateralPath δ E c) := by
  have hs (d : ℤ) (v : ℤ → ℕ → ℤ) (t : ℕ) :
      Measurable (fun E : ExpSample => walkSlope δ (fun j => E (v d j)) t) := by
    induction t with
    | zero => rw [show (fun E : ExpSample => walkSlope δ (fun j => E (v d j)) 0) = fun _ => 0 from rfl]
              exact measurable_const
    | succ t ih => simpa only [walkSlope] using (ih.fun_add measurable_const).fun_sub (measurable_pi_apply _)
  have hz (v : ℕ → ℤ) (t : ℕ) :
      Measurable (fun E : ExpSample => walkPath δ (fun j => E (v j)) t) := by
    induction t with
    | zero => exact measurable_const
    | succ t ih => simpa only [walkPath] using ih.fun_add (hs 0 (fun _ => v) t)
  cases c with
  | ofNat t =>
    unfold bilateralPath rightIncrements
    exact (measurable_const.fun_mul (measurable_const.fun_sub (measurable_pi_apply 1))).fun_add (hz _ _)
  | negSucc t =>
    unfold bilateralPath leftIncrements
    exact hz _ _

end BorelRenewal
