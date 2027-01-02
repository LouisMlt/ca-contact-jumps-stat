module

public import CAFrequency.ThresholdGapMean
public import CAFrequency.LocalSecants
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

open Filter Set FixedLevelFaithful
open scoped Topology

namespace CAFrequency

noncomputable section

private theorem mul_log_one_add_inv_mono {z w : ℝ} (hz : 0 < z) (hzw : z ≤ w) :
    z * Real.log (1 + z⁻¹) ≤ w * Real.log (1 + w⁻¹) := by
  have hw := hz.trans_le hzw
  have hr : 0 ≤ z / w := div_nonneg hz.le hw.le
  have hr' : z / w ≤ 1 := (div_le_one hw).mpr hzw
  have he : z / w * (1 + z⁻¹) + (1 - z / w) * 1 = 1 + w⁻¹ := by
    field_simp [hz.ne', hw.ne']
    ring
  have h := strictConcaveOn_log_Ioi.concaveOn.2
    (show 1 + z⁻¹ ∈ Ioi (0 : ℝ) by simp only [mem_Ioi]; positivity)
    (show (1 : ℝ) ∈ Ioi 0 by norm_num) hr (sub_nonneg.mpr hr')
    (show z / w + (1 - z / w) = 1 by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero, he] at h
  calc
    _ = (z / w * Real.log (1 + z⁻¹)) * w := by field_simp [hw.ne']
    _ ≤ Real.log (1 + w⁻¹) * w := mul_le_mul_of_nonneg_right h hw.le
    _ = _ := mul_comm _ _

theorem firstCritical_log_drop_bound {z w : ℝ} (hz : 1 < z) (hzw : z ≤ w) :
    Real.log (firstCritical z) - Real.log (firstCritical w) ≤
      (1 + (Real.log z)⁻¹) * ((w - z) / z) := by
  have hw := hz.trans_le hzw
  have hz0 := zero_lt_one.trans hz
  have hw0 := zero_lt_one.trans hw
  have hL : 0 < Real.log (1 + z⁻¹) := Real.log_pos (by have := inv_pos.mpr hz0; linarith)
  have hR : 0 < Real.log (1 + w⁻¹) := Real.log_pos (by have := inv_pos.mpr hw0; linarith)
  have hlog := Real.log_le_log (mul_pos hz0 hL) (mul_log_one_add_inv_mono hz0 hzw)
  rw [Real.log_mul hz0.ne' hL.ne', Real.log_mul hw0.ne' hR.ne'] at hlog
  have h₁ := (log_ratio_gap_bounds hz0 hw0).2
  have h₂ := (log_ratio_gap_bounds (Real.log_pos hz) (Real.log_pos hw)).2
  have h₂' := div_le_div_of_nonneg_right h₁ (Real.log_pos hz).le
  unfold firstCritical
  rw [one_div, one_div, Real.log_div hL.ne' (Real.log_pos hz).ne',
    Real.log_div hR.ne' (Real.log_pos hw).ne']
  rw [add_mul, one_mul, ← div_eq_inv_mul]
  linarith

theorem ca_log_slope_drop_le_threshold_log_drop {a : ℕ → ℕ} {z : ℕ → ℝ} {k : ℕ} {α : ℝ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z) (hk : 0 < k)
    (hα : 0 < α) (hα' : α ≤ 1) (i : ℕ) :
    Real.log (caSlope k α a i) - Real.log (caSlope k α a (i + 1)) ≤
      Real.log (firstCritical (z i)) - Real.log (firstCritical (z (i + 1))) := by
  obtain ⟨v, hv, hl⟩ := ca_slope_mean_value (k := k) ha hz hα i
  obtain ⟨w, hw, hr⟩ := ca_slope_mean_value (k := k) ha hz hα (i + 1)
  have hp (j : ℕ) : 0 < firstCritical (z j) := firstCritical_pos (hz.2.1 j)
  have hS (j : ℕ) : 0 < Real.log (a j : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < a j by have := (tail_state_allowed ha j).2; omega))
  have hv0 := (hS i).trans hv.1
  have hw0 := (hS (i + 1)).trans hw.1
  have hK : 0 < (k : ℝ) / α := div_pos (by exact_mod_cast hk) hα
  have hpow := mul_le_mul_of_nonneg_left (Real.log_le_log hv0 (hv.2.trans hw.1).le)
    (sub_nonneg.mpr hα')
  have hmid := ca_threshold_log_increment hz i
  have hA := mul_le_mul_of_nonneg_left (sub_le_sub_right hv.2.le (Real.log (a i : ℝ))) (hp i).le
  have hB := mul_nonneg (hp (i + 1)).le (sub_nonneg.mpr hw.1.le)
  have hΓ := mul_le_mul_of_nonneg_left (show
      Real.log (rho (a i)) + firstCritical (z i) * (v - Real.log (a i : ℝ)) ≤
      Real.log (rho (a (i + 1))) + firstCritical (z (i + 1)) * (w - Real.log (a (i + 1) : ℝ)) by
    linarith only [hmid, hA, hB]) (Nat.cast_nonneg k)
  rw [hl, hr]
  simp only [Real.log_mul (mul_ne_zero (mul_ne_zero hK.ne' (hp _).ne') (Real.exp_ne_zero _))
    (Real.rpow_pos_of_pos hv0 _).ne',
    Real.log_mul (mul_ne_zero (mul_ne_zero hK.ne' (hp _).ne') (Real.exp_ne_zero _))
      (Real.rpow_pos_of_pos hw0 _).ne',
    Real.log_mul (mul_ne_zero hK.ne' (hp _).ne') (Real.exp_ne_zero _),
    Real.log_mul hK.ne' (hp _).ne', Real.log_exp, Real.log_rpow hv0, Real.log_rpow hw0]
  linarith only [hΓ, hpow]

/-- The bound is uniform in the radius and includes tied CA transitions. -/
theorem ca_positive_local_margin_eventually_dominated {a : ℕ → ℕ} {z : ℕ → ℝ} {γ α ε : ℝ}
    {k : ℕ} (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hk : 0 < k) (hα : 0 < α) (hα' : α ≤ 1) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ R,
      max (localSignedSupportingMargin (caX α a) (caY k a) R (i + 1)) 0 ≤
        (1 + ε) * thresholdGaps z i := by
  have hzi := ca_threshold_index_asymptotic_of_threshold_scales hz.2.1 hsc
  have hshift : Tendsto (fun i : ℕ => ((i + 1 : ℕ) : ℝ) / (i : ℝ)) atTop (𝓝 1) := by
    have h := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_add 1
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with i hi
    have hi0 : (i : ℝ) ≠ 0 := by exact_mod_cast (show i ≠ 0 by omega)
    simp only [Nat.cast_succ, Function.comp_apply]
    field_simp [hi0]
  have hratio : Tendsto (fun i => ((i + 1 : ℕ) : ℝ) / (z i / Real.log (z i))) atTop (𝓝 1) := by
    have h := hshift.div hzi one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with i hi
    have hi0 : (i : ℝ) ≠ 0 := by exact_mod_cast (show i ≠ 0 by omega)
    dsimp
    field_simp [hi0, (zero_lt_one.trans (hz.2.1 i)).ne', (Real.log_pos (hz.2.1 i)).ne']
  have hcorrect := (tendsto_inv_atTop_zero.comp (tendsto_logThreshold_atTop hsc)).const_add 1
  rw [add_zero] at hcorrect
  have hlim := hratio.mul hcorrect
  rw [mul_one] at hlim
  filter_upwards [hlim.eventually (Iio_mem_nhds (show (1 : ℝ) < 1 + ε by linarith))] with i hi R
  let C := (1 + (Real.log (z i))⁻¹) * ((z (i + 1) - z i) / z i)
  have hC : 0 ≤ C := mul_nonneg (by have := inv_pos.mpr (Real.log_pos (hz.2.1 i)); linarith)
    (div_nonneg (sub_nonneg.mpr (hz.1 (Nat.le_succ i))) (zero_lt_one.trans (hz.2.1 i)).le)
  have hlog := (ca_log_slope_drop_le_threshold_log_drop ha hz hk hα hα' i).trans
    (firstCritical_log_drop_bound (hz.2.1 i) (hz.1 (Nat.le_succ i)))
  calc
    _ ≤ ((i + 1 : ℕ) : ℝ) * max (Real.log (caSlope k α a i) - Real.log (caSlope k α a (i + 1))) 0 :=
      positive_local_margin_le_adjacent (caX_strictMono ha hα) (caY_strictMono ha hk) R i
    _ ≤ ((i + 1 : ℕ) : ℝ) * C := mul_le_mul_of_nonneg_left (max_le hlog hC) (by positivity)
    _ = (((i + 1 : ℕ) : ℝ) / (z i / Real.log (z i)) * (1 + (Real.log (z i))⁻¹)) * thresholdGaps z i := by
      unfold C thresholdGaps
      field_simp [(zero_lt_one.trans (hz.2.1 i)).ne', (Real.log_pos (hz.2.1 i)).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right hi.le (thresholdGaps_nonneg hz.1 hz.2.1 i)

end

end CAFrequency
