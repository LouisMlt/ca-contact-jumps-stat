module

public import CAFrequency.Arithmetic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

open Set FixedLevelFaithful
open scoped BigOperators

namespace CAFrequency

noncomputable section

theorem ca_clean_slope_factorization {a : ℕ → ℕ} (ha : CATailEnumeration a)
    {i k p : ℕ} {α : ℝ} (hα : 0 < α) (hp : Nat.Prime p) (hfresh : ¬ p ∣ a i)
    (hstep : a (i + 1) = a i * p) :
    caSlope k α a i = rho (a i) ^ k * A k (p : ℝ) /
      (Real.log (p : ℝ) * α * avgDerivative (Real.log (a i : ℝ)) (Real.log (p : ℝ)) α) := by
  have ha1 : 1 < a i := by have := (tail_state_allowed ha i).2; omega
  have hnum : Y k (a i * p) - Y k (a i) = rho (a i) ^ k * A k (p : ℝ) := by
    rw [Y, Y, rho_mul_fresh_prime hp hfresh, mul_pow]
    unfold A
    ring
  have hden : X α (a i * p) - X α (a i) =
      Real.log (p : ℝ) * α * avgDerivative (Real.log (a i : ℝ)) (Real.log (p : ℝ)) α := by
    rw [X_mul α (by omega : 0 < a i) hp.pos]
    exact power_increment_integral (Real.log_pos (by exact_mod_cast ha1))
      (Real.log_pos (by exact_mod_cast hp.one_lt)) hα
  change (Y k (a (i + 1)) - Y k (a i)) / (X α (a (i + 1)) - X α (a i)) = _
  rw [hstep, hnum, hden]

/-- Factor the power-increment integral at a unit base point. -/
def normalizedPowerIncrement (α u : ℝ) : ℝ := avgDerivative 1 u α

theorem avgDerivative_factorization {t d α : ℝ} (ht : 0 < t) (hd : 0 < d) :
    avgDerivative t d α = t ^ (α - 1) * normalizedPowerIncrement α (d / t) := by
  unfold normalizedPowerIncrement avgDerivative
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r hr
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hr
  have hbase : 0 < 1 + r * (d / t) :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hr.1 (div_pos hd ht).le)
  change (t + r * d) ^ (α - 1) = t ^ (α - 1) * (1 + r * (d / t)) ^ (α - 1)
  rw [← Real.mul_rpow ht.le hbase.le, show t * (1 + r * (d / t)) = t + r * d by
    field_simp [ht.ne']]

private theorem log_one_add_mul_sub_le_abs {u v r : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hr : r ∈ Icc (0 : ℝ) 1) :
    Real.log (1 + r * u) - Real.log (1 + r * v) ≤ |u - v| := by
  have hA : 0 < 1 + r * u := by have := mul_nonneg hr.1 hu; linarith
  have hB : 0 < 1 + r * v := by have := mul_nonneg hr.1 hv; linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hA hB)
  rw [Real.log_div hA.ne' hB.ne'] at h
  refine h.trans ?_
  rw [show (1 + r * u) / (1 + r * v) - 1 = r * (u - v) / (1 + r * v) by
    field_simp [hB.ne']; ring]
  refine (div_le_iff₀ hB).mpr ?_
  calc
    _ ≤ r * |u - v| := mul_le_mul_of_nonneg_left (le_abs_self _) hr.1
    _ ≤ |u - v| := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hr.2 (abs_nonneg _)
    _ ≤ _ := le_mul_of_one_le_right (abs_nonneg _) (by have := mul_nonneg hr.1 hv; linarith)

private theorem log_normalizedPowerIncrement_sub_le {α u v : ℝ}
    (hα : 0 < α) (hu : 0 < u) (hv : 0 < v) :
    Real.log (normalizedPowerIncrement α u) - Real.log (normalizedPowerIncrement α v) ≤
      |α - 1| * |u - v| := by
  let B := |α - 1| * |u - v|
  have hpoint (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      (1 + r * u) ^ (α - 1) ≤ Real.exp B * (1 + r * v) ^ (α - 1) := by
    have hA : 0 < 1 + r * u := by have := mul_nonneg hr.1 hu.le; linarith
    have hB : 0 < 1 + r * v := by have := mul_nonneg hr.1 hv.le; linarith
    have hl := log_one_add_mul_sub_le_abs hu.le hv.le hr
    have hh := log_one_add_mul_sub_le_abs hv.le hu.le hr
    rw [abs_sub_comm v u] at hh
    have habs : |Real.log (1 + r * u) - Real.log (1 + r * v)| ≤ |u - v| :=
      abs_le.mpr ⟨by linarith only [hh], hl⟩
    have hscaled : (α - 1) * (Real.log (1 + r * u) - Real.log (1 + r * v)) ≤ B := by
      calc
        _ ≤ |(α - 1) * (Real.log (1 + r * u) - Real.log (1 + r * v))| := le_abs_self _
        _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left habs (abs_nonneg _)
    rw [Real.rpow_def_of_pos hA, Real.rpow_def_of_pos hB, ← Real.exp_add, Real.exp_le_exp]
    dsimp [B]
    nlinarith only [hscaled]
  have hfu := avgDerivative_continuous (alpha := α) zero_lt_one hu
  have hfv := avgDerivative_continuous (alpha := α) zero_lt_one hv
  rw [← uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hfu hfv
  have hI := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (by norm_num : (0 : ℝ) ≤ 1)
    hfu.intervalIntegrable (hfv.const_mul (Real.exp B)).intervalIntegrable hpoint
  rw [intervalIntegral.integral_const_mul] at hI
  have hposU : 0 < normalizedPowerIncrement α u := avgDerivative_pos zero_lt_one hu hα
  have hposV : 0 < normalizedPowerIncrement α v := avgDerivative_pos zero_lt_one hv hα
  have hlog := Real.log_le_log hposU hI
  change Real.log (normalizedPowerIncrement α u) ≤
    Real.log (Real.exp B * normalizedPowerIncrement α v) at hlog
  rw [Real.log_mul (Real.exp_ne_zero _) hposV.ne', Real.log_exp] at hlog
  exact sub_le_iff_le_add.mpr hlog

theorem log_normalizedPowerIncrement_lipschitz {α u v : ℝ} (hα : 0 < α)
    (hu : 0 < u) (hv : 0 < v) :
    |Real.log (normalizedPowerIncrement α u) - Real.log (normalizedPowerIncrement α v)| ≤
      |α - 1| * |u - v| := by
  have h := log_normalizedPowerIncrement_sub_le hα hv hu
  rw [abs_sub_comm v u] at h
  exact abs_le.mpr ⟨by linarith only [h], log_normalizedPowerIncrement_sub_le hα hu hv⟩

/-- The first-order log secant is computed from its actual width-weighted
mean of the slopes. The intermediate weights retain the exponential tilt. -/
theorem log_weighted_exp_mean_eq_derivative {ι : Type*} (F : Finset ι) (hF : F.Nonempty)
    (w b : ι → ℝ) (hw : ∀ i ∈ F, 0 < w i) {h : ℝ} (hh : 0 < h) :
    ∃ t ∈ Ioo 0 h,
      Real.log ((∑ i ∈ F, w i * Real.exp (h * b i)) / (∑ i ∈ F, w i)) / h =
        (∑ i ∈ F, w i * Real.exp (t * b i) * b i) /
          (∑ i ∈ F, w i * Real.exp (t * b i)) := by
  let s (t : ℝ) := ∑ i ∈ F, w i * Real.exp (t * b i)
  let s' (t : ℝ) := ∑ i ∈ F, w i * Real.exp (t * b i) * b i
  have hpos (t : ℝ) : 0 < s t :=
    Finset.sum_pos (fun i hi => mul_pos (hw i hi) (Real.exp_pos _)) hF
  have hderiv (t : ℝ) : HasDerivAt s (s' t) t := by
    refine HasDerivAt.fun_sum (fun i hi => ?_)
    simpa only [id_eq, one_mul, mul_assoc] using
      (((hasDerivAt_id t).mul_const (b i)).exp.const_mul (w i))
  let f (t : ℝ) := Real.log (s t)
  have hf (t : ℝ) : HasDerivAt f (s' t / s t) t := (hderiv t).log (hpos t).ne'
  obtain ⟨t, ht, he⟩ := exists_hasDerivAt_eq_slope f (fun t => s' t / s t) hh
    (fun t _ => (hf t).continuousAt.continuousWithinAt) (fun t _ => hf t)
  refine ⟨t, ht, ?_⟩
  have hs0 : s 0 = ∑ i ∈ F, w i := by simp [s]
  rw [← hs0, Real.log_div (hpos h).ne' (hpos 0).ne']
  exact (by simpa only [sub_zero, f] using he.symm)

end

end CAFrequency
