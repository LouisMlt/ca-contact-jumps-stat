module

public import CAFrequency.CAFaceDiscrepancy
public import CAFrequency.Ties
public import CAFrequency.CAWindowDomination

@[expose] public section

open Filter Set FixedLevelFaithful
open scoped BigOperators Topology

namespace CAFrequency

noncomputable section

/-- All numerical edges have light logarithmic widths, even at tied levels. -/
theorem ca_log_width_le_log_threshold {a : ℕ → ℕ} {z : ℕ → ℝ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z) (i : ℕ) :
    Real.log (a (i + 1) : ℝ) - Real.log (a i : ℝ) ≤ Real.log (z i) := by
  obtain ⟨hl, hr⟩ := hz.2.2 i
  have hex : ∃ p, p.Prime ∧ (a i).factorization p < (a (i + 1)).factorization p := by
    by_contra! h
    have hh : (a (i + 1)).factorization ≤ (a i).factorization := by
      intro p
      by_cases hp : p.Prime
      · exact h p hp
      · simp only [Nat.factorization_eq_zero_of_not_prime _ hp, le_refl]
    have hd := (Nat.factorization_le_iff_dvd hr.1.ne' hl.1.ne').mp hh
    exact (ha.strictMono (Nat.lt_succ_self i)).not_ge (Nat.le_of_dvd hl.1 hd)
  obtain ⟨p, hp, hpinc⟩ := hex
  have hd : p ∣ a (i + 1) := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_dvd h] at hpinc
    omega
  have hdiv := ca_of_remove_growing_prime hp hl hr hpinc
  have hpz : (p : ℝ) ≤ z i := by
    have hb := (globalCAMax_iff_exponent_boundaries hr.1 hr.2.1).mp hr p hp
    have hc := (hb.2.resolve_left (by omega)).trans
      (criticalValue_antitone_exponent hp (by decide : 1 ≤ 1) (by omega))
    rw [← firstCritical_nat] at hc
    exact le_of_not_gt (fun h => (firstCritical_strictAnti (hz.2.1 i) h).not_ge hc)
  let w := a (i + 1) / p
  have hw : 0 < w := Nat.div_pos (Nat.le_of_dvd hr.1 hd) hp.pos
  have hmul : a (i + 1) = w * p := (Nat.div_mul_cancel hd).symm
  apply tied_adjacent_log_width (allowed := CA) hl.1 hw hp.one_lt hpz hmul ⟨_, hdiv⟩
  intro u hu hb
  by_contra! h
  obtain ⟨j, hj⟩ := (ha.complete u).mp ⟨hu, (tail_state_allowed ha i).2.trans h.le⟩
  have hlow : i < j := ha.strictMono.lt_iff_lt.mp (hj.symm ▸ h)
  have hhigh : j < i + 1 := ha.strictMono.lt_iff_lt.mp (hj.symm ▸ hb)
  omega

/-- A lower bound on the log drop of the critical level, valid before any asymptotic comparison. -/
theorem firstCritical_log_drop_lower {z w : ℝ} (hz : 1 < z) (hzw : z ≤ w) :
    z * ((w - z) / (w * (z + 1))) ≤ Real.log (firstCritical z) - Real.log (firstCritical w) := by
  have hz0 := zero_lt_one.trans hz
  have hw0 := hz0.trans_le hzw
  have hw := hz.trans_le hzw
  let A (x : ℝ) := Real.log (1 + x⁻¹)
  have hAz : 0 < A z := Real.log_pos (by have := inv_pos.mpr hz0; linarith)
  have hAw : 0 < A w := Real.log_pos (by have := inv_pos.mpr hw0; linarith)
  have h1z : 0 < 1 + z⁻¹ := by positivity
  have h1w : 0 < 1 + w⁻¹ := by positivity
  have hlo : (w - z) / (z * w * (1 + z⁻¹)) ≤ A z - A w := by
    have h := (log_ratio_gap_bounds h1w h1z).1
    have he : (1 + z⁻¹ - (1 + w⁻¹)) / (1 + z⁻¹) = (w - z) / (z * w * (1 + z⁻¹)) := by
      field_simp [hz0.ne', hw0.ne', h1z.ne']
      ring
    rw [he] at h
    exact h
  have hAub : A z ≤ z⁻¹ := by
    have h := Real.log_le_sub_one_of_pos h1z
    dsimp [A]
    linarith only [h]
  have hDiff0 : 0 ≤ A z - A w := (div_nonneg (sub_nonneg.mpr hzw) (by positivity)).trans hlo
  calc
    _ = z * ((w - z) / (z * w * (1 + z⁻¹))) := by
      field_simp [hz0.ne', hw0.ne', h1z.ne', show z + 1 ≠ 0 by positivity]
    _ ≤ z * (A z - A w) := mul_le_mul_of_nonneg_left hlo hz0.le
    _ ≤ (A z - A w) / A z := by
      apply (le_div_iff₀ hAz).mpr
      have hh := mul_le_mul_of_nonneg_left hAub (mul_nonneg hz0.le hDiff0)
      convert hh using 1
      field_simp [hz0.ne']
    _ ≤ Real.log (A z) - Real.log (A w) := (log_ratio_gap_bounds hAw hAz).1
    _ ≤ Real.log (firstCritical z) - Real.log (firstCritical w) := by
      have hh := Real.log_le_log (Real.log_pos hz) (Real.log_le_log hz0 hzw)
      unfold firstCritical
      rw [one_div, one_div]
      change Real.log (A z) - Real.log (A w) ≤ Real.log (A z / Real.log z) - Real.log (A w / Real.log w)
      rw [Real.log_div hAz.ne' (Real.log_pos hz).ne', Real.log_div hAw.ne' (Real.log_pos hw).ne']
      linarith only [hh]

theorem ca_logSlope_threshold_profile {a : ℕ → ℕ} {z : ℕ → ℝ} {k : ℕ} {α γ : ℝ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hk : 0 < k) (hα : 0 < α) :
    Tendsto (fun i => Real.log (caSlope k α a i) -
      (Real.log ((k : ℝ) / α) + k * γ - α * Real.log (z i) +
        ((k : ℝ) - 1) * Real.log (Real.log (z i)))) atTop (𝓝 0) := by
  have h := ((ca_log_slope_asymptotic_of_threshold_scales hk hα ha hz hsc).add
    (hsc.threshold.const_mul α)).sub
    ((tendsto_log_logThreshold_sub_index hz.2.1 hsc).const_mul ((k : ℝ) - 1))
  simp only [mul_zero, add_zero, sub_zero] at h
  exact h.congr fun i => by dsimp [logarithmicSlopeProfile, caIndexLog]; ring

/-- Reversals of late elementary slopes have comparable threshold coordinates,
uniformly over the right endpoint. -/
theorem ca_reversal_log_threshold_width {a : ℕ → ℕ} {z : ℕ → ℝ} {k : ℕ} {α γ η : ℝ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hk : 0 < k) (hα : 0 < α) (hη : 0 < η) :
    ∀ᶠ u in atTop, ∀ v, u ≤ v → caSlope k α a u ≤ caSlope k α a v →
      Real.log (z v) - Real.log (z u) ≤ η := by
  let C := Real.log ((k : ℝ) / α) + k * γ
  let β := (k : ℝ) - 1
  let e (i : ℕ) := Real.log (caSlope k α a i) -
    (C - α * Real.log (z i) + β * Real.log (Real.log (z i)))
  have he : Tendsto e atTop (𝓝 0) := ca_logSlope_threshold_profile ha hz hsc hk hα
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp he (α * η / 4) (by positivity)
  filter_upwards [eventually_ge_atTop N, (tendsto_logThreshold_atTop hsc).eventually_ge_atTop
    (2 * |β| / α)] with u hu hlo v huv hs
  have hlogu := Real.log_pos (hz.2.1 u)
  have hlogv := Real.log_pos (hz.2.1 v)
  have hlog := Real.log_le_log (zero_lt_one.trans (hz.2.1 u)) (hz.1 huv)
  have hloglog := (log_ratio_gap_bounds hlogu hlogv).2
  have hnonneg : 0 ≤ Real.log (Real.log (z v)) - Real.log (Real.log (z u)) :=
    sub_nonneg.mpr (Real.log_le_log hlogu hlog)
  have hb : |β| ≤ (α / 2) * Real.log (z u) := by
    change 2 * |β| / α ≤ Real.log (z u) at hlo
    have hh := (div_le_iff₀ hα).mp hlo
    linarith only [hh]
  have hh : β * (Real.log (Real.log (z v)) - Real.log (Real.log (z u))) ≤
      (α / 2) * (Real.log (z v) - Real.log (z u)) := calc
    _ ≤ |β| * (Real.log (Real.log (z v)) - Real.log (Real.log (z u))) :=
      mul_le_mul_of_nonneg_right (le_abs_self β) hnonneg
    _ ≤ |β| * ((Real.log (z v) - Real.log (z u)) / Real.log (z u)) :=
      mul_le_mul_of_nonneg_left hloglog (abs_nonneg β)
    _ ≤ ((α / 2) * Real.log (z u)) * ((Real.log (z v) - Real.log (z u)) / Real.log (z u)) :=
      mul_le_mul_of_nonneg_right hb (div_nonneg (sub_nonneg.mpr hlog) hlogu.le)
    _ = _ := by field_simp [hlogu.ne']
  have hu' := hN u hu
  have hv' := hN v (hu.trans huv)
  rw [Real.dist_eq, sub_zero, abs_lt] at hu' hv'
  have hlogs := Real.log_le_log (secant_pos (caX_strictMono ha hα) (caY_strictMono ha hk)
    (Nat.lt_succ_self u)) hs
  change Real.log (caSlope k α a u) ≤ Real.log (caSlope k α a v) at hlogs
  have hs' : (α / 2) * (Real.log (z v) - Real.log (z u)) ≤ (α / 2) * η := by
    dsimp only [e] at hu' hv'
    nlinarith only [hlogs, hh, hu'.1, hv'.2]
  exact le_of_mul_le_mul_left hs' (by positivity)

private theorem firstCritical_upper {z : ℝ} (hz : 1 < z) :
    firstCritical z ≤ (z * Real.log z)⁻¹ := by
  have hz0 := zero_lt_one.trans hz
  have hlog := Real.log_pos hz
  unfold firstCritical
  rw [← one_div (z * Real.log z), ← div_div]
  refine div_le_div_of_nonneg_right ?_ hlog.le
  have h := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / z by positivity)
  linarith only [h]

private theorem ca_logR_change_le {a : ℕ → ℕ} {z : ℕ → ℝ} (ha : CATailEnumeration a)
    (hz : SharedThresholdCoordinates a z) {u v : ℕ} (huv : u ≤ v) :
    Real.log (rho (a v)) - Real.log (rho (a u)) ≤ firstCritical (z u) *
      (Real.log (a v : ℝ) - Real.log (a u : ℝ)) := by
  induction v, huv using Nat.le_induction with
  | base => simp
  | succ v huv ih =>
    have hv := ca_threshold_log_increment hz v
    have hl : Real.log (a v : ℝ) ≤ Real.log (a (v + 1) : ℝ) := Real.log_le_log (by exact_mod_cast (show 0 < a v by have := (tail_state_allowed ha v).2; omega))
      (by exact_mod_cast ha.strictMono.monotone (Nat.le_succ v))
    have h := mul_le_mul_of_nonneg_right (firstCritical_antitone (hz.2.1 u) (hz.1 huv))
      (sub_nonneg.mpr hl)
    rw [← hv] at h
    linarith only [ih, h, show firstCritical (z u) * (Real.log (↑(a (v + 1)) : ℝ) - Real.log (a u : ℝ)) =
      firstCritical (z u) * (Real.log (a v : ℝ) - Real.log (a u : ℝ)) +
        firstCritical (z u) * (Real.log (a (v + 1) : ℝ) - Real.log (a v : ℝ)) by ring]

private theorem ca_log_width_interval {a : ℕ → ℕ} {z : ℕ → ℝ} (ha : CATailEnumeration a)
    (hz : SharedThresholdCoordinates a z) {u v : ℕ} (huv : u ≤ v) :
    Real.log (a (v + 1) : ℝ) - Real.log (a u : ℝ) ≤
      (((v - u : ℕ) : ℝ) + 1) * Real.log (z v) := by
  induction v, huv using Nat.le_induction with
  | base => simpa only [Nat.sub_self, Nat.cast_zero, zero_add, one_mul] using ca_log_width_le_log_threshold ha hz u
  | succ v huv ih =>
    have hmono := Real.log_le_log (zero_lt_one.trans (hz.2.1 v)) (hz.1 (Nat.le_succ v))
    have h := mul_le_mul_of_nonneg_left hmono (show 0 ≤ (((v - u : ℕ) : ℝ) + 1) by positivity)
    have hwidth := ca_log_width_le_log_threshold ha hz (v + 1)
    rw [show v + 1 - u = v - u + 1 by omega, Nat.cast_add, Nat.cast_one, add_mul]
    linarith only [ih, h, hwidth]

/-- Comparison of the exact mean-value formula at the two ends of a reversal. -/
theorem ca_log_drop_of_slope_reversal {a : ℕ → ℕ} {z : ℕ → ℝ} {k u v : ℕ} {α : ℝ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hk : 0 < k) (hα : 0 < α) (hα' : α ≤ 1) (huv : u < v)
    (hs : caSlope k α a u ≤ caSlope k α a v) :
    Real.log (firstCritical (z u)) - Real.log (firstCritical (z v)) ≤
      ((k : ℝ) * (z u * Real.log (z u))⁻¹ + (1 - α) / Real.log (a u : ℝ)) *
        ((((v - u : ℕ) : ℝ) + 1) * Real.log (z v)) := by
  let t (i : ℕ) := Real.log (a i : ℝ)
  let R (i : ℕ) := Real.log (rho (a i))
  have ht0 (i : ℕ) : 0 < t i :=
    Real.log_pos (by exact_mod_cast (show 1 < a i by have := (tail_state_allowed ha i).2; omega))
  have htM (i j : ℕ) (hij : i ≤ j) : t i ≤ t j :=
    Real.log_le_log (by exact_mod_cast (show 0 < a i by have := (tail_state_allowed ha i).2; omega))
      (by exact_mod_cast ha.strictMono.monotone hij)
  obtain ⟨x, hx, hsu⟩ := ca_slope_mean_value (k := k) ha hz hα u
  obtain ⟨y, hy, hsv⟩ := ca_slope_mean_value (k := k) ha hz hα v
  have hx0 := (ht0 u).trans hx.1
  have hy0 := (ht0 v).trans hy.1
  have hK : 0 < (k : ℝ) / α := div_pos (by exact_mod_cast hk) hα
  have hϕ (i : ℕ) : 0 < firstCritical (z i) := firstCritical_pos (hz.2.1 i)
  have he (i : ℕ) (r : ℝ) (hr : 0 < r)
      (h : caSlope k α a i = ((k : ℝ) / α) * firstCritical (z i) *
        Real.exp ((k : ℝ) * (R i + firstCritical (z i) * (r - t i))) * r ^ (1 - α)) :
      Real.log (caSlope k α a i) = Real.log ((k : ℝ) / α) + Real.log (firstCritical (z i)) +
        (k : ℝ) * (R i + firstCritical (z i) * (r - t i)) + (1 - α) * Real.log r := by
    rw [h, Real.log_mul (mul_pos (mul_pos hK (hϕ i)) (Real.exp_pos _)).ne' (Real.rpow_pos_of_pos hr _).ne',
      Real.log_mul (mul_pos hK (hϕ i)).ne' (Real.exp_ne_zero _),
      Real.log_mul hK.ne' (hϕ i).ne', Real.log_exp, Real.log_rpow hr]
  have hlogs := Real.log_le_log (secant_pos (caX_strictMono ha hα) (caY_strictMono ha hk)
    (Nat.lt_succ_self u)) hs
  change Real.log (caSlope k α a u) ≤ Real.log (caSlope k α a v) at hlogs
  rw [he u x hx0 hsu, he v y hy0 hsv] at hlogs
  have hRleft : 0 ≤ firstCritical (z u) * (x - t u) := mul_nonneg (hϕ u).le (sub_nonneg.mpr hx.1.le)
  have hRright : R v + firstCritical (z v) * (y - t v) ≤ R (v + 1) := by
    have h := mul_le_mul_of_nonneg_left (sub_le_sub_right hy.2.le (t v)) (hϕ v).le
    have hh := ca_threshold_log_increment hz v
    change R (v + 1) - R v = firstCritical (z v) * (t (v + 1) - t v) at hh
    linarith only [h, hh]
  have hrise : R (v + 1) - R u ≤ (z u * Real.log (z u))⁻¹ * (t (v + 1) - t u) :=
    (ca_logR_change_le ha hz (huv.le.trans (Nat.le_succ v))).trans
      (mul_le_mul_of_nonneg_right (firstCritical_upper (hz.2.1 u))
        (sub_nonneg.mpr (htM u (v + 1) (by omega))))
  have hΔ : Real.log y - Real.log x ≤ (t (v + 1) - t u) / t u := by
    have ha := Real.log_le_log (ht0 u) hx.1.le
    have hb := Real.log_le_log hy0 hy.2.le
    have hc := (log_ratio_gap_bounds (ht0 u) (ht0 (v + 1))).2
    linarith only [ha, hb, hc]
  have ht := ca_log_width_interval ha hz huv.le
  change t (v + 1) - t u ≤ _ at ht
  have hcoef : 0 ≤ (k : ℝ) * (z u * Real.log (z u))⁻¹ + (1 - α) / t u :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr
      (mul_nonneg (zero_lt_one.trans (hz.2.1 u)).le (Real.log_pos (hz.2.1 u)).le)))
      (div_nonneg (sub_nonneg.mpr hα') (ht0 u).le)
  calc
    _ ≤ ((k : ℝ) * (z u * Real.log (z u))⁻¹ + (1 - α) / t u) * (t (v + 1) - t u) := by
      have hR := mul_le_mul_of_nonneg_left hrise (Nat.cast_nonneg (α := ℝ) k)
      have hX := mul_le_mul_of_nonneg_left hΔ (sub_nonneg.mpr hα')
      simp only [div_eq_mul_inv] at hX ⊢
      nlinarith only [hlogs, hR, hX, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hRleft,
        mul_le_mul_of_nonneg_left hRright (Nat.cast_nonneg (α := ℝ) k)]
    _ ≤ _ := mul_le_mul_of_nonneg_left ht hcoef

theorem ca_threshold_reversal_bound {a : ℕ → ℕ} {z : ℕ → ℝ} {k : ℕ} {α γ : ℝ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hk : 0 < k) (hα : 0 < α) (hα' : α < 1) :
    ThresholdReversalBound (caSlope k α a) z (1 - α) := by
  intro ε hε
  let δ := 1 - α
  have hδ : 0 < δ := sub_pos.mpr hα'
  let P (b : ℝ) := b ^ 3 * (δ + (b - 1))
  have hP : Continuous P := by dsimp [P]; fun_prop
  have hpn : ∀ᶠ b in 𝓝 1, P b < δ + ε := by
    have hP1 : P 1 < δ + ε := by simpa [P] using (show δ < δ + ε by linarith)
    exact (hP.continuousAt (x := 1)).eventually (Iio_mem_nhds hP1)
  obtain ⟨r, hr, hrad⟩ := Metric.eventually_nhds_iff.mp hpn
  let b := 1 + r / 2
  have hb : 1 < b := by dsimp [b]; linarith
  have hbP := hrad (show dist b 1 < r by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hb.le)]
    dsimp [b]
    linarith)
  let t (i : ℕ) := Real.log (a i : ℝ)
  have ht0 (i : ℕ) : 0 < t i :=
    Real.log_pos (by exact_mod_cast (show 1 < a i by have := (tail_state_allowed ha i).2; omega))
  have hzTop : Tendsto z atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_logThreshold_atTop hsc)).congr
      (fun i => Real.exp_log (zero_lt_one.trans (hz.2.1 i)))
  have hzRatio : Tendsto (fun u => z u / t u) atTop (𝓝 1) := by
    have hh := (tendsto_log_ca_state_div_threshold ha hz.2.1 hsc).inv₀ one_ne_zero
    rw [inv_one] at hh
    simpa only [inv_div] using hh
  have hsum : Tendsto (fun u => (k : ℝ) / Real.log (z u) + δ * (z u / t u))
      atTop (𝓝 δ) := by
    simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero, mul_one, zero_add] using
      (((tendsto_inv_atTop_zero.comp (tendsto_logThreshold_atTop hsc)).const_mul (k : ℝ)).add (hzRatio.const_mul δ))
  have hun : Tendsto (fun u => 1 + (z u)⁻¹) atTop (𝓝 1) := by
    simpa only [Function.comp_apply, add_zero] using (tendsto_inv_atTop_zero.comp hzTop).const_add (1 : ℝ)
  filter_upwards [ca_reversal_log_threshold_width ha hz hsc hk hα (Real.log_pos hb),
    hun.eventually (Iio_mem_nhds hb),
    hsum.eventually (Iio_mem_nhds (show δ < δ + (b - 1) by linarith)),
    (tendsto_logThreshold_atTop hsc).eventually_ge_atTop 1] with u hu hb₁ hb₂ hlogu v huv hs
  have hz0 := zero_lt_one.trans (hz.2.1 u)
  have hw0 := zero_lt_one.trans (hz.2.1 v)
  have hlog0 := Real.log_pos (hz.2.1 u)
  have hlogv := Real.log_pos (hz.2.1 v)
  have hzw := hz.1 huv.le
  have hq : z v / z u ≤ b := by
    have h := hu v huv.le hs
    rw [← Real.log_div hw0.ne' hz0.ne', ← Real.exp_le_exp, Real.exp_log (div_pos hw0 hz0),
      Real.exp_log (zero_lt_one.trans hb)] at h
    exact h
  have hl : Real.log (z v) / Real.log (z u) ≤ b := by
    have hupper := (log_ratio_gap_bounds hz0 hw0).2
    have hbound : (z v - z u) / z u ≤ b - 1 := by rwa [sub_div, div_self hz0.ne', sub_le_sub_iff_right]
    change 1 ≤ Real.log (z u) at hlogu
    have h := mul_le_mul_of_nonneg_left hlogu (sub_nonneg.mpr hb.le)
    apply (div_le_iff₀ hlog0).mpr
    nlinarith only [hupper, hbound, h]
  let L : ℝ := ((v - u : ℕ) : ℝ) + 1
  let F : ℝ := (z v / z u) * (1 + (z u)⁻¹) * (Real.log (z v) / Real.log (z u)) *
    ((k : ℝ) / Real.log (z u) + δ * (z u / t u))
  have hfactor : F ≤ P b := by
    have h₁ : 0 ≤ z v / z u := (div_pos hw0 hz0).le
    have h₂ : 0 ≤ 1 + (z u)⁻¹ := by positivity
    have h₃ : 0 ≤ Real.log (z v) / Real.log (z u) := div_nonneg hlogv.le hlog0.le
    have h₄ : 0 ≤ (k : ℝ) / Real.log (z u) + δ * (z u / t u) := by positivity
    have hb01 := zero_lt_one.trans hb
    have hprod := mul_le_mul (mul_le_mul (mul_le_mul hq hb₁.le h₂ hb01.le) hl h₃
      (mul_nonneg hb01.le hb01.le)) hb₂.le h₄ (mul_nonneg (mul_nonneg hb01.le hb01.le) hb01.le)
    simpa only [F, P, pow_succ, pow_zero, one_mul] using hprod
  have hlo := firstCritical_log_drop_lower (hz.2.1 u) hzw
  have hhi := ca_log_drop_of_slope_reversal ha hz hk hα hα'.le huv hs
  let A := z v * (z u + 1) / (z u * Real.log (z u))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  calc
    _ = (z u * ((z v - z u) / (z v * (z u + 1)))) * A := by
      dsimp [A]
      field_simp [hz0.ne', hw0.ne', hlog0.ne', show z u + 1 ≠ 0 by positivity]
    _ ≤ _ := mul_le_mul_of_nonneg_right (hlo.trans hhi) hA
    _ = F * L := by
      dsimp [F, L, A, δ, t]
      field_simp [hz0.ne', hlog0.ne', show Real.log (a u : ℝ) ≠ 0 from (ht0 u).ne']
    _ ≤ (δ + ε) * L := mul_le_mul_of_nonneg_right (hfactor.trans hbP.le) (by dsimp [L]; positivity)

theorem ca_reversal_endpoints_located {a : ℕ → ℕ} {z : ℕ → ℝ} {k : ℕ} {α γ : ℝ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hk : 0 < k) (hα : 0 < α) :
    ReversalEndpointsLocated (caSlope k α a) := by
  let β := (k : ℝ) - 1 - α
  let C := Real.log ((k : ℝ) / α) + k * γ
  let f := logarithmicSlopeProfile α β C
  have he : Tendsto (fun u => Real.log (caSlope k α a u) - f u) atTop (𝓝 0) :=
    ca_log_slope_asymptotic_of_threshold_scales hk hα ha hz hsc
  have hspos (i : ℕ) : 0 < caSlope k α a i :=
    secant_pos (caX_strictMono ha hα) (caY_strictMono ha hk) (Nat.lt_succ_self i)
  have hdrop := eventually_logarithmicSlopeProfile_drop_ge (β := β) (C := C) hα
  obtain ⟨U, hU⟩ := eventually_atTop.1 hdrop
  have hminus : Tendsto (fun i => Real.log (caSlope k α a i)) atTop atBot := by
    refine tendsto_atBot.2 fun A => ?_
    have hdiv : Tendsto (fun i : ℕ => Real.log ((i : ℝ) + 2)) atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_atTop_mono
        (fun i : ℕ => show (i : ℝ) ≤ (i : ℝ) + 2 by linarith) tendsto_natCast_atTop_atTop)
    have hbound := hdiv.eventually_ge_atTop (Real.log ((U : ℝ) + 2) + (f U + 1 - A) / (α / 2))
    filter_upwards [hbound, eventually_ge_atTop U, he.eventually
      (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with i hi hUi herr
    have h := hU U le_rfl i hUi
    have hb : (f U + 1 - A) / (α / 2) ≤ Real.log ((i : ℝ) + 2) - Real.log ((U : ℝ) + 2) := by linarith
    have hb' := (div_le_iff₀ (show 0 < α / 2 by positivity)).mp hb
    change Real.log (caSlope k α a i) - f i < 1 at herr
    change (α / 2) * (Real.log ((i : ℝ) + 2) - Real.log ((U : ℝ) + 2)) ≤ f U - f i at h
    linarith only [h, hb', herr, show (Real.log ((i : ℝ) + 2) - Real.log ((U : ℝ) + 2)) * (α / 2) =
      (α / 2) * (Real.log ((i : ℝ) + 2) - Real.log ((U : ℝ) + 2)) by ring]
  constructor
  · intro N
    have hE (j : ℕ) : ∀ᶠ i in atTop, Real.log (caSlope k α a i) < Real.log (caSlope k α a j) :=
      hminus.eventually (eventually_lt_atBot _)
    have hf : ∀ᶠ i in atTop, ∀ j ∈ Finset.range N,
        Real.log (caSlope k α a i) < Real.log (caSlope k α a j) :=
      (Filter.eventually_all_finset (Finset.range N)).mpr (fun j _ => hE j)
    filter_upwards [hf] with i hi j _ hj
    by_contra! h
    exact (hi j (Finset.mem_range.mpr h)).not_ge (Real.log_le_log (hspos j) hj)
  · let η := Real.log (3 / 2)
    have hη : 0 < η := Real.log_pos (by norm_num)
    obtain ⟨J, hJ⟩ := Metric.tendsto_atTop.mp he (α * η / 4) (by positivity)
    refine ⟨2, by decide, ?_⟩
    filter_upwards [hdrop, eventually_ge_atTop (max 2 J)] with i hi hiJ j hij hrev
    have hi' := hJ i ((le_max_right 2 J).trans hiJ)
    have hj' := hJ j ((le_max_right 2 J).trans (hiJ.trans hij.le))
    rw [Real.dist_eq, sub_zero, abs_lt] at hi' hj'
    have hcomp := Real.log_le_log (hspos i) hrev
    have hprof := hi j hij.le
    change (α / 2) * (Real.log ((j : ℝ) + 2) - Real.log ((i : ℝ) + 2)) ≤ f i - f j at hprof
    have hh : Real.log ((j : ℝ) + 2) - Real.log ((i : ℝ) + 2) ≤ η := by
      apply le_of_mul_le_mul_left _ (show 0 < α / 2 by positivity)
      nlinarith only [hprof, hcomp, hi'.1, hj'.2]
    have hrat : ((j : ℝ) + 2) / ((i : ℝ) + 2) ≤ 3 / 2 := by
      rw [← Real.log_div (by positivity : (j : ℝ) + 2 ≠ 0) (by positivity : (i : ℝ) + 2 ≠ 0),
        ← Real.exp_le_exp, Real.exp_log (by positivity), Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)] at hh
      exact hh
    have hj := (div_le_iff₀ (show 0 < (i : ℝ) + 2 by positivity)).mp hrat
    have hi2 : (2 : ℝ) ≤ i := by exact_mod_cast (le_max_left 2 J).trans hiJ
    exact_mod_cast (show (j : ℝ) ≤ 2 * (i : ℝ) by linarith only [hj, hi2])

end

end CAFrequency
