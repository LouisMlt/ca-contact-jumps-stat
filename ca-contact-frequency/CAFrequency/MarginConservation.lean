module

public import CAFrequency.HullMargins
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter
open scoped BigOperators Topology

namespace CAFrequency

noncomputable section

private theorem sum_weighted_drops (f : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ Finset.range N, ((i : ℝ) + 1) * (f i - f (i + 1))) =
      (∑ i ∈ Finset.range N, f i) - N * f N := by
  induction N with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Nat.cast_succ]
      ring

private theorem tendsto_mean_weighted_drops_of_tendsto_zero {e : ℕ → ℝ}
    (he : Tendsto e atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ *
      ∑ i ∈ Finset.range N, ((i : ℝ) + 1) * (e i - e (i + 1))) atTop (𝓝 0) := by
  have h := he.cesaro.sub he
  rw [sub_self] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  have hNz : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  rw [sum_weighted_drops, mul_sub, ← mul_assoc, inv_mul_cancel₀ hNz, one_mul]

private theorem log_increment_bounds (a : ℝ) (ha : 0 < a) :
    (a + 1)⁻¹ ≤ Real.log (a + 1) - Real.log a ∧
      Real.log (a + 1) - Real.log a ≤ a⁻¹ := by
  have hb : 0 < a + 1 := by positivity
  rw [← Real.log_div hb.ne' ha.ne']
  have hlo := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
  have hhi := Real.log_le_sub_one_of_pos (div_pos hb ha)
  constructor
  · convert hlo using 1
    field_simp [ha.ne', hb.ne']; ring
  · convert hhi using 1
    field_simp [ha.ne']; ring

private theorem tendsto_shifted_nat_atTop (d : ℝ) (hd : 0 ≤ d) :
    Tendsto (fun n : ℕ => (n : ℝ) + d) atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right hd) tendsto_natCast_atTop_atTop

private theorem tendsto_nat_succ_div_add (d : ℝ) (hd : 0 < d) :
    Tendsto (fun n : ℕ => ((n : ℝ) + 1) / ((n : ℝ) + d)) atTop (𝓝 1) := by
  have hi := tendsto_inv_atTop_zero.comp (tendsto_shifted_nat_atTop d hd.le)
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hi.const_mul (d - 1))
  simp only [mul_zero, sub_zero] at h
  refine h.congr (fun n => ?_)
  dsimp
  field_simp [show (n : ℝ) + d ≠ 0 by positivity]; ring

private theorem tendsto_weighted_log_increment :
    Tendsto (fun i : ℕ => ((i : ℝ) + 1) *
      (Real.log ((i : ℝ) + 3) - Real.log ((i : ℝ) + 2))) atTop (𝓝 1) := by
  refine (tendsto_nat_succ_div_add 3 (by norm_num)).squeeze
    (tendsto_nat_succ_div_add 2 (by norm_num)) ?_ ?_
  · intro i
    have h := (log_increment_bounds ((i : ℝ) + 2) (by positivity)).1
    rw [show (i : ℝ) + 2 + 1 = i + 3 by ring] at h
    simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left h
      (show 0 ≤ (i : ℝ) + 1 by positivity)
  · intro i
    have h := (log_increment_bounds ((i : ℝ) + 2) (by positivity)).2
    rw [show (i : ℝ) + 2 + 1 = i + 3 by ring] at h
    simpa only [div_eq_mul_inv] using mul_le_mul_of_nonneg_left h
      (show 0 ≤ (i : ℝ) + 1 by positivity)

private theorem tendsto_weighted_log_log_increment :
    Tendsto (fun i : ℕ => ((i : ℝ) + 1) *
      (Real.log (Real.log ((i : ℝ) + 3)) - Real.log (Real.log ((i : ℝ) + 2))))
      atTop (𝓝 0) := by
  have h := tendsto_inv_atTop_zero.comp
    (Real.tendsto_log_atTop.comp (tendsto_shifted_nat_atTop 2 (by norm_num)))
  refine (tendsto_const_nhds (x := (0 : ℝ))).squeeze h ?_ ?_
  · intro i
    have hpos : 1 < (i : ℝ) + 2 := by
      have hi : 0 ≤ (i : ℝ) := by positivity
      linarith
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (Real.log_le_log
      (Real.log_pos hpos) (Real.log_le_log (by positivity) (by linarith))))
  · intro i
    let a := (i : ℝ) + 2
    let b := (i : ℝ) + 3
    have hi0 : 0 ≤ (i : ℝ) := by positivity
    have ha : 0 < Real.log a := Real.log_pos (by dsimp [a]; linarith)
    have hb : 0 < Real.log b := Real.log_pos (by dsimp [b]; linarith)
    have hlog : Real.log (Real.log b) - Real.log (Real.log a) ≤
        (Real.log b - Real.log a) / Real.log a := by
      rw [← Real.log_div hb.ne' ha.ne']
      convert Real.log_le_sub_one_of_pos (div_pos hb ha) using 1
      field_simp [ha.ne']
    have hinc : Real.log b - Real.log a ≤ a⁻¹ := by
      have h := (log_increment_bounds a (by dsimp [a]; positivity)).2
      rwa [show a + 1 = b by dsimp [a, b]; ring] at h
    have hratio : ((i : ℝ) + 1) * a⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (by dsimp [a]; positivity)]
      dsimp [a]
      linarith
    change ((i : ℝ) + 1) * (Real.log (Real.log b) - Real.log (Real.log a)) ≤ (Real.log a)⁻¹
    calc
      _ ≤ ((i : ℝ) + 1) * (a⁻¹ / Real.log a) :=
        mul_le_mul_of_nonneg_left (hlog.trans (div_le_div_of_nonneg_right hinc ha.le))
          (by positivity)
      _ = (((i : ℝ) + 1) * a⁻¹) / Real.log a := by ring
      _ ≤ _ := by simpa [one_div] using div_le_div_of_nonneg_right hratio ha.le

/-- A shifted logarithmic profile, defined at the initial edge as well. The
shift has no effect on the asymptotic coefficient. -/
def logarithmicSlopeProfile (α β C : ℝ) (i : ℕ) : ℝ :=
  C - α * Real.log ((i : ℝ) + 2) + β * Real.log (Real.log ((i : ℝ) + 2))

theorem tendsto_mean_weighted_logSlope_drops {f : ℕ → ℝ} {α β C : ℝ}
    (h : Tendsto (fun i => f i - logarithmicSlopeProfile α β C i) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ *
      ∑ i ∈ Finset.range N, ((i : ℝ) + 1) * (f i - f (i + 1))) atTop (𝓝 α) := by
  have hp := (tendsto_weighted_log_increment.const_mul α).sub
    (tendsto_weighted_log_log_increment.const_mul β)
  simp only [mul_one, mul_zero, sub_zero] at hp
  have hp' : Tendsto (fun i : ℕ => ((i : ℝ) + 1) *
      (logarithmicSlopeProfile α β C i - logarithmicSlopeProfile α β C (i + 1))) atTop (𝓝 α) := by
    refine hp.congr (fun i => ?_)
    simp only [logarithmicSlopeProfile, Nat.cast_succ]
    rw [show (i : ℝ) + 1 + 2 = i + 3 by ring]
    ring
  have hs := hp'.cesaro.add (tendsto_mean_weighted_drops_of_tendsto_zero h)
  rw [add_zero] at hs
  refine hs.congr (fun N => ?_)
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by ring)

/-- The deterministic conservation step for a global hull with a fitted
log-slope asymptotic. The critical input is the full fitted profile. -/
theorem tendsto_supportingMargin_mean_of_fitted_profile {x y : ℕ → ℝ} (hx : StrictMono x)
    (hy : StrictMono y) {c : ℕ → ℕ} (hc : StrictMono c) (h0 : c 0 = 0)
    (hface : ∀ j, AdjacentContacts x y (c j) (c (j + 1))) {α β C : ℝ}
    (hprofile : Tendsto (fun i => Real.log (fittedSlope x y c hc h0 i) -
      logarithmicSlopeProfile α β C i) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, supportingMargin x y (i + 1))
      atTop (𝓝 α) := by
  refine (tendsto_mean_weighted_logSlope_drops hprofile).congr (fun N => ?_)
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by
    simpa only [Nat.cast_succ] using (supportingMargin_eq_logSlope_drop hx hy hc h0 hface i).symm)

end

end CAFrequency
