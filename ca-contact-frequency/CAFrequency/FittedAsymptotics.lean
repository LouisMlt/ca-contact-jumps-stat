module

public import CAFrequency.MarginConservation
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter
open scoped Topology

namespace CAFrequency

noncomputable section

theorem eventually_logarithmicSlopeProfile_drop_ge {α β C : ℝ} (hα : 0 < α) :
    ∀ᶠ u : ℕ in atTop, ∀ v : ℕ, u ≤ v →
      (α / 2) * (Real.log ((v : ℝ) + 2) - Real.log ((u : ℝ) + 2)) ≤
        logarithmicSlopeProfile α β C u - logarithmicSlopeProfile α β C v := by
  have hdiv : Tendsto (fun u : ℕ => Real.log ((u : ℝ) + 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_atTop_mono (fun n : ℕ => show (n : ℝ) ≤ (n : ℝ) + 2 by linarith)
        tendsto_natCast_atTop_atTop)
  filter_upwards [hdiv.eventually_ge_atTop (2 * |β| / α)] with u hu v huv
  let a := Real.log ((u : ℝ) + 2)
  let b := Real.log ((v : ℝ) + 2)
  have ha : 0 < a := by
    have h0 : 0 ≤ (u : ℝ) := by positivity
    exact Real.log_pos (by linarith)
  have hcast : (u : ℝ) ≤ v := by exact_mod_cast huv
  have hab : a ≤ b := Real.log_le_log (by positivity) (add_le_add_left hcast 2)
  have hb : 0 < b := ha.trans_le hab
  have hlog : Real.log b - Real.log a ≤ (b - a) / a := by
    rw [← Real.log_div hb.ne' ha.ne']
    convert Real.log_le_sub_one_of_pos (div_pos hb ha) using 1
    field_simp [ha.ne']
  have hβ : |β| ≤ (α / 2) * a := by
    have hh := mul_le_mul_of_nonneg_left hu (show 0 ≤ α / 2 by positivity)
    change (α / 2) * (2 * |β| / α) ≤ (α / 2) * a at hh
    convert hh using 1
    field_simp [hα.ne']
  have hpos := sub_nonneg.mpr (Real.log_le_log ha hab)
  have hcmp : β * (Real.log b - Real.log a) ≤ (α / 2) * (b - a) := calc
    _ ≤ |β| * (Real.log b - Real.log a) := mul_le_mul_of_nonneg_right (le_abs_self β) hpos
    _ ≤ |β| * ((b - a) / a) := mul_le_mul_of_nonneg_left hlog (abs_nonneg β)
    _ ≤ (α / 2 * a) * ((b - a) / a) :=
      mul_le_mul_of_nonneg_right hβ (div_nonneg (sub_nonneg.mpr hab) ha.le)
    _ = _ := by field_simp [ha.ne']
  change (α / 2) * (b - a) ≤
    (C - α * a + β * Real.log a) - (C - α * b + β * Real.log b)
  linarith only [hcmp, show β * (Real.log b - Real.log a) =
    β * Real.log b - β * Real.log a by ring]

/-- Endpoint reversal traps the profile variation across each face between
the two elementary approximation errors. Width-weighted secants then inherit
the same profile, without any restriction on the widths. -/
theorem tendsto_fitted_logSlope_sub_of_elementary {x y : ℕ → ℝ} (hx : StrictMono x)
    (hy : StrictMono y) {c : ℕ → ℕ} (hc : StrictMono c) (h0 : c 0 = 0)
    (hface : ∀ j, AdjacentContacts x y (c j) (c (j + 1))) {f : ℕ → ℝ}
    (hanti : ∀ᶠ u : ℕ in atTop, ∀ v : ℕ, u ≤ v → f v ≤ f u)
    (hs : Tendsto (fun i => Real.log (edgeSlope x y i) - f i) atTop (𝓝 0)) :
    Tendsto (fun i => Real.log (fittedSlope x y c hc h0 i) - f i) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hs ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hs (ε / 4) (by positivity)
  obtain ⟨A, hA⟩ := eventually_atTop.1 hanti
  refine ⟨c (max N A), fun i hi => ?_⟩
  obtain ⟨j, hL, hR⟩ := index_in_contact_gap hc (show c 0 ≤ i by simp [h0])
  let u := c j
  let v := c (j + 1) - 1
  have hj : max N A ≤ j := by
    by_contra! hj
    exact (not_lt_of_ge (hi.trans' (hc.monotone (Nat.succ_le_of_lt hj)))) hR
  have hu : max N A ≤ u := hj.trans hc.le_apply
  have hui : u ≤ i := hL
  have hiv : i ≤ v := by dsimp [v]; omega
  have hanti' (p q : ℕ) (hp : u ≤ p) (hpq : p ≤ q) : f q ≤ f p :=
    hA p ((le_max_right N A).trans (hu.trans hp)) q hpq
  have herr (p : ℕ) (hp : u ≤ p) :
      -(ε / 4) < Real.log (edgeSlope x y p) - f p ∧
        Real.log (edgeSlope x y p) - f p < ε / 4 := by
    have h := hN p ((le_max_left N A).trans (hu.trans hp))
    simpa only [Real.dist_eq, sub_zero, abs_lt] using h
  have hrev := adjacent_face_endpoint_reversal hx (hface j)
  have hlogrev : Real.log (edgeSlope x y u) ≤ Real.log (edgeSlope x y v) :=
    Real.log_le_log (secant_pos hx hy (Nat.lt_succ_self u)) (hrev.1.trans hrev.2)
  have hspan : f u - f v ≤ ε / 2 := by
    linarith only [hlogrev, (herr u le_rfl).1, (herr v (hui.trans hiv)).2]
  have hedge (p : ℕ) (hp : p ∈ Finset.Ico (c j) (c (j + 1))) :
      Real.exp (f i - 3 * ε / 4) ≤ edgeSlope x y p ∧
        edgeSlope x y p ≤ Real.exp (f i + 3 * ε / 4) := by
    have hpL : u ≤ p := (Finset.mem_Ico.1 hp).1
    have hpR : p ≤ v := by have := (Finset.mem_Ico.1 hp).2; dsimp [v]; omega
    have hpos : 0 < edgeSlope x y p := secant_pos hx hy (Nat.lt_succ_self p)
    rw [← Real.exp_log hpos, Real.exp_le_exp, Real.exp_le_exp]
    constructor
    · linarith only [(herr p hpL).1, hspan, hanti' u i le_rfl hui, hanti' p v hpL hpR]
    · linarith only [(herr p hpL).2, hspan, hanti' u p le_rfl hpL, hanti' i v hui hiv]
  have hμ := secant_between_edgeSlopes hx (hface j).1 hedge
  have hlow := Real.log_le_log (Real.exp_pos _) hμ.1
  have hhigh := Real.log_le_log (secant_pos hx hy (hface j).1) hμ.2
  simp only [Real.log_exp] at hlow hhigh
  rw [fittedSlope_eq_secant hc h0 hL hR, Real.dist_eq, sub_zero, abs_lt]
  constructor <;> linarith

theorem tendsto_supportingMargin_mean_of_elementary_profile {x y : ℕ → ℝ} (hx : StrictMono x)
    (hy : StrictMono y) {c : ℕ → ℕ} (hc : StrictMono c) (h0 : c 0 = 0)
    (hface : ∀ j, AdjacentContacts x y (c j) (c (j + 1))) {α β C : ℝ} (hα : 0 < α)
    (hs : Tendsto (fun i => Real.log (edgeSlope x y i) - logarithmicSlopeProfile α β C i)
      atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, supportingMargin x y (i + 1))
      atTop (𝓝 α) := by
  apply tendsto_supportingMargin_mean_of_fitted_profile hx hy hc h0 hface
  apply tendsto_fitted_logSlope_sub_of_elementary hx hy hc h0 hface _ hs
  filter_upwards [eventually_logarithmicSlopeProfile_drop_ge (β := β) (C := C) hα] with u hu v huv
  have hcast : (u : ℝ) ≤ v := by exact_mod_cast huv
  have hlog : Real.log ((u : ℝ) + 2) ≤ Real.log ((v : ℝ) + 2) :=
    Real.log_le_log (by positivity) (add_le_add_left hcast 2)
  exact sub_nonneg.mp ((mul_nonneg (by positivity) (sub_nonneg.mpr hlog)).trans (hu v huv))

end

end CAFrequency
