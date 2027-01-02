module

public import CAFrequency.CAConservation

@[expose] public section

open Filter FixedLevelFaithful
open scoped BigOperators Topology

namespace CAFrequency

noncomputable section

/-- Positive at every edge index and asymptotic to `log i`. -/
def caIndexLog (i : ℕ) : ℝ := Real.log ((i : ℝ) + 2)

private theorem caIndexLog_pos (i : ℕ) : 0 < caIndexLog i := by
  have hi : 0 ≤ (i : ℝ) := by positivity
  exact Real.log_pos (by linarith)

private theorem tendsto_caIndexLog_atTop : Tendsto caIndexLog atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_atTop_mono
    (fun n : ℕ => show (n : ℝ) ≤ (n : ℝ) + 2 by linarith) tendsto_natCast_atTop_atTop)

/-- The classical input from counting critical levels and evaluating the
classical Euler product. All three profiles refer to the full numerical CA
enumeration. These statements precede the elementary slope calculation. -/
structure CAThresholdScales (a : ℕ → ℕ) (z : ℕ → ℝ) (γ : ℝ) : Prop where
  threshold : Tendsto (fun i => Real.log (z i) - (caIndexLog i + Real.log (caIndexLog i)))
    atTop (𝓝 0)
  abscissa : Tendsto (fun i => Real.log (Real.log (a i : ℝ)) -
    (caIndexLog i + Real.log (caIndexLog i))) atTop (𝓝 0)
  ordinate : Tendsto (fun i => Real.log (rho (a i)) - Real.log (caIndexLog i)) atTop (𝓝 γ)

theorem tendsto_logThreshold_atTop {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ}
    (h : CAThresholdScales a z γ) : Tendsto (Real.log ∘ z) atTop atTop := by
  have hbase := tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_caIndexLog_atTop
  apply tendsto_atTop_mono' atTop _ hbase
  filter_upwards [tendsto_caIndexLog_atTop.eventually_ge_atTop (1 : ℝ),
    h.threshold.eventually (Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num))] with i hi he
  have hlog := Real.log_nonneg hi
  change caIndexLog i + -1 ≤ Real.log (z i)
  change (-1 : ℝ) < Real.log (z i) - (caIndexLog i + Real.log (caIndexLog i)) at he
  linarith

theorem tendsto_log_ca_state_div_threshold {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ}
    (ha : CATailEnumeration a) (hz : ∀ i, 1 < z i) (hsc : CAThresholdScales a z γ) :
    Tendsto (fun i => Real.log (a i : ℝ) / z i) atTop (𝓝 1) := by
  have h := Real.continuous_exp.continuousAt.tendsto.comp (hsc.abscissa.sub hsc.threshold)
  simp only [sub_self, Real.exp_zero] at h
  refine h.congr (fun i => ?_)
  have h₁ : 0 < Real.log (a i : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < a i by have := (tail_state_allowed ha i).2; omega))
  have h₂ := zero_lt_one.trans (hz i)
  rw [← Real.exp_log (div_pos h₁ h₂), Real.log_div h₁.ne' h₂.ne']
  simp only [Function.comp_apply]
  congr 1
  ring

theorem tendsto_log_logThreshold_sub_index {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ}
    (hz : ∀ i, 1 < z i) (h : CAThresholdScales a z γ) :
    Tendsto (fun i => Real.log (Real.log (z i)) - Real.log (caIndexLog i)) atTop (𝓝 0) := by
  have hs : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have he := h.threshold.mul (tendsto_inv_atTop_zero.comp tendsto_caIndexLog_atTop)
  have hr : Tendsto (fun i => Real.log (z i) / caIndexLog i) atTop (𝓝 1) := by
    have hsum := ((tendsto_const_nhds (x := (1 : ℝ))).add
      (hs.comp tendsto_caIndexLog_atTop)).add he
    simp only [add_zero, mul_zero] at hsum
    refine hsum.congr (fun i => ?_)
    dsimp
    field_simp [(caIndexLog_pos i).ne']; ring
  simpa only [Function.comp_def, Real.log_div (Real.log_pos (hz _)).ne'
    (caIndexLog_pos _).ne', Real.log_one] using (Real.continuousAt_log one_ne_zero).tendsto.comp hr

private theorem tendsto_log_firstCritical_normalized {z : ℕ → ℝ} (hz : ∀ i, 1 < z i)
    (hzi : Tendsto z atTop atTop) : Tendsto (fun i => Real.log (firstCritical (z i)) +
      Real.log (z i) + Real.log (Real.log (z i))) atTop (𝓝 0) := by
  have hinv := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_mono (fun i => show z i ≤ z i + 1 by linarith) hzi)
  have hlow := (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  rw [sub_zero] at hlow
  have hp : Tendsto (fun i => z i * Real.log (1 + (z i)⁻¹)) atTop (𝓝 1) := by
    refine hlow.squeeze tendsto_const_nhds ?_ ?_
    · intro i
      have hpos : 0 < z i := zero_lt_one.trans (hz i)
      have hnonzero : 1 + (z i)⁻¹ ≠ 0 := by positivity
      have h := mul_le_mul_of_nonneg_left
        (Real.one_sub_inv_le_log_of_pos (show 0 < 1 + (z i)⁻¹ by positivity)) hpos.le
      convert h using 1
      dsimp
      field_simp [hpos.ne', hnonzero, show z i + 1 ≠ 0 by positivity]; ring
    · intro i
      have hpos : 0 < z i := zero_lt_one.trans (hz i)
      have h := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (show 0 < 1 + (z i)⁻¹ by positivity)) hpos.le
      convert h using 1
      field_simp [hpos.ne']; ring
  have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hp
  rw [Real.log_one] at hlog
  refine hlog.congr (fun i => ?_)
  have hpos : 0 < z i := zero_lt_one.trans (hz i)
  have hn : 0 < Real.log (1 + (z i)⁻¹) := Real.log_pos (by have := inv_pos.mpr hpos; linarith)
  change Real.log (z i * Real.log (1 + (z i)⁻¹)) = _
  rw [Real.log_mul hpos.ne' hn.ne', firstCritical, one_div,
    Real.log_div hn.ne' (Real.log_pos (hz i)).ne']
  ring

private theorem tendsto_caIndexLog_succ_sub :
    Tendsto (fun i => caIndexLog (i + 1) - caIndexLog i) atTop (𝓝 0) := by
  have h := tendsto_inv_atTop_zero.comp (tendsto_atTop_mono
    (fun n : ℕ => show (n : ℝ) ≤ (n : ℝ) + 2 by linarith) tendsto_natCast_atTop_atTop)
  refine (tendsto_const_nhds (x := (0 : ℝ))).squeeze h ?_ ?_
  · intro i
    apply sub_nonneg.mpr (Real.log_le_log (by positivity) ?_)
    push_cast
    linarith
  · intro i
    have h := (log_increment_bounds ((i : ℝ) + 2) (by positivity)).2
    change caIndexLog (i + 1) - caIndexLog i ≤ ((i : ℝ) + 2)⁻¹
    simpa only [caIndexLog, Nat.cast_succ, show (i : ℝ) + 1 + 2 = i + 2 + 1 by ring] using h

private theorem tendsto_log_caIndexLog_succ_sub :
    Tendsto (fun i => Real.log (caIndexLog (i + 1)) - Real.log (caIndexLog i)) atTop (𝓝 0) := by
  have h := tendsto_caIndexLog_succ_sub.div_atTop tendsto_caIndexLog_atTop
  refine (tendsto_const_nhds (x := (0 : ℝ))).squeeze h ?_ ?_
  · intro i
    refine sub_nonneg.mpr (Real.log_le_log (caIndexLog_pos i) (Real.log_le_log (by positivity) ?_))
    push_cast
    linarith
  · intro i
    change Real.log (caIndexLog (i + 1)) - Real.log (caIndexLog i) ≤ _
    rw [← Real.log_div (caIndexLog_pos (i + 1)).ne' (caIndexLog_pos i).ne']
    convert Real.log_le_sub_one_of_pos (div_pos (caIndexLog_pos (i + 1)) (caIndexLog_pos i)) using 1
    field_simp [(caIndexLog_pos i).ne']

theorem tendsto_logThreshold_succ_sub {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ}
    (h : CAThresholdScales a z γ) :
    Tendsto (fun i => Real.log (z (i + 1)) - Real.log (z i)) atTop (𝓝 0) := by
  have hs : Tendsto (fun i : ℕ => i + 1) atTop atTop :=
    (strictMono_nat_of_lt_succ fun i => show i + 1 < (i + 1) + 1 by omega).tendsto_atTop
  have hb := (((h.threshold.comp hs).sub h.threshold).add tendsto_caIndexLog_succ_sub).add
    tendsto_log_caIndexLog_succ_sub
  simpa only [sub_self, add_zero] using hb.congr (fun i => by dsimp; ring)

theorem tendsto_logThreshold_offset_sub {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ}
    (hsc : CAThresholdScales a z γ) (j : ℕ) :
    Tendsto (fun i => Real.log (z (i + j)) - Real.log (z i)) atTop (𝓝 0) := by
  induction j with
  | zero => simp [tendsto_const_nhds]
  | succ j ih =>
    have hshift : Tendsto (fun i : ℕ => i + j) atTop atTop :=
      tendsto_atTop_mono (fun i => Nat.le_add_right i j) tendsto_id
    have h := ((tendsto_logThreshold_succ_sub hsc).comp hshift).add ih
    simp only [add_zero] at h
    exact h.congr (fun i => by dsimp; rw [← Nat.add_assoc]; ring)

theorem ca_threshold_index_asymptotic_of_threshold_scales {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ}
    (hz : ∀ i, 1 < z i) (h : CAThresholdScales a z γ) :
    Tendsto (fun i => (z i / Real.log (z i)) / (i : ℝ)) atTop (𝓝 1) := by
  have hlog := h.threshold.sub (tendsto_log_logThreshold_sub_index hz h)
  have hscale : Tendsto (fun i => (z i / Real.log (z i)) / ((i : ℝ) + 2)) atTop (𝓝 1) := by
    have he := Real.continuous_exp.continuousAt.tendsto.comp hlog
    simp only [sub_self, Real.exp_zero] at he
    refine he.congr (fun i => ?_)
    have ha := (zero_lt_one.trans (hz i)).ne'
    have hb := (Real.log_pos (hz i)).ne'
    have hc : (i : ℝ) + 2 ≠ 0 := by positivity
    have hpos : 0 < (z i / Real.log (z i)) / ((i : ℝ) + 2) := by
      exact div_pos (div_pos (zero_lt_one.trans (hz i)) (Real.log_pos (hz i))) (by positivity)
    rw [← Real.exp_log hpos, Real.log_div (div_ne_zero ha hb) hc, Real.log_div ha hb]
    dsimp [caIndexLog]
    ring
  have hinv := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hratio : Tendsto (fun i : ℕ => ((i : ℝ) + 2) / (i : ℝ)) atTop (𝓝 1) := by
    have he := (tendsto_const_nhds (x := (1 : ℝ))).add (hinv.const_mul 2)
    simp only [mul_zero, add_zero] at he
    refine he.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with i hi
    have hi0 : (i : ℝ) ≠ 0 := by exact_mod_cast (show i ≠ 0 by omega)
    dsimp
    field_simp [hi0]
  have he := hscale.mul hratio
  rw [mul_one] at he
  exact he.congr (fun i => by
    rw [← mul_div_assoc, div_mul_cancel₀ _ (show (i : ℝ) + 2 ≠ 0 by positivity)])

private theorem tendsto_sub_of_between_successive {w v f : ℕ → ℝ} {L : ℝ}
    (h : Tendsto (fun i => w i - f i) atTop (𝓝 L))
    (hstep : Tendsto (fun i => f (i + 1) - f i) atTop (𝓝 0))
    (hb : ∀ i, w i ≤ v i ∧ v i ≤ w (i + 1)) :
    Tendsto (fun i => v i - f i) atTop (𝓝 L) := by
  have hs : Tendsto (fun i : ℕ => i + 1) atTop atTop :=
    (strictMono_nat_of_lt_succ fun i => show i + 1 < (i + 1) + 1 by omega).tendsto_atTop
  have h' := (h.comp hs).add hstep
  rw [add_zero] at h'
  have hplus : Tendsto (fun i => w (i + 1) - f i) atTop (𝓝 L) :=
    h'.congr (fun _ => by dsimp; ring)
  exact h.squeeze hplus (fun i => sub_le_sub_right (hb i).1 _) (fun i => sub_le_sub_right (hb i).2 _)

theorem ca_log_slope_asymptotic_of_threshold_scales {a : ℕ → ℕ} {z : ℕ → ℝ}
    {k : ℕ} {α γ : ℝ} (hk : 0 < k) (hα : 0 < α) (ha : CATailEnumeration a)
    (hz : SharedThresholdCoordinates a z) (h : CAThresholdScales a z γ) :
    Tendsto (fun i => Real.log (caSlope k α a i) - logarithmicSlopeProfile α
      ((k : ℝ) - 1 - α) (Real.log ((k : ℝ) / α) + k * γ) i) atTop (𝓝 0) := by
  choose v hv hs using fun i => ca_slope_mean_value (k := k) ha hz hα i
  let R (i : ℕ) := Real.log (rho (a i)) + firstCritical (z i) *
    (v i - Real.log (a i : ℝ))
  have ha1 (i : ℕ) : 1 < (a i : ℝ) := by
    exact_mod_cast (show 1 < a i from lt_of_lt_of_le (by norm_num) (tail_state_allowed ha i).2)
  have hv0 (i : ℕ) : 0 < v i := (Real.log_pos (ha1 i)).trans (hv i).1
  have hstep : Tendsto (fun i =>
      (caIndexLog (i + 1) + Real.log (caIndexLog (i + 1))) -
        (caIndexLog i + Real.log (caIndexLog i))) atTop (𝓝 0) := by
    simpa only [add_sub_add_comm, add_zero] using
      (tendsto_caIndexLog_succ_sub.add tendsto_log_caIndexLog_succ_sub)
  have hV := tendsto_sub_of_between_successive h.abscissa hstep (v := Real.log ∘ v) (fun i =>
      ⟨Real.log_le_log (Real.log_pos (ha1 i)) (hv i).1.le,
        Real.log_le_log (hv0 i) (hv i).2.le⟩)
  have hR := tendsto_sub_of_between_successive h.ordinate tendsto_log_caIndexLog_succ_sub
    (v := R) (fun i => by
      have hz0 := (firstCritical_pos (hz.2.1 i)).le
      dsimp [R]
      refine ⟨le_add_of_nonneg_right (mul_nonneg hz0 (sub_nonneg.mpr (hv i).1.le)), ?_⟩
      have hinc := ca_threshold_log_increment hz i
      have hb := mul_le_mul_of_nonneg_left
        (sub_le_sub_right (hv i).2.le (Real.log (a i : ℝ))) hz0
      linarith only [hinc, hb])
  have hzi := Real.tendsto_exp_atTop.comp (tendsto_logThreshold_atTop h)
  have hzInf : Tendsto z atTop atTop := hzi.congr
    (fun i => Real.exp_log (zero_lt_one.trans (hz.2.1 i)))
  have hφ := tendsto_log_firstCritical_normalized hz.2.1 hzInf
  have hLL := tendsto_log_logThreshold_sub_index hz.2.1 h
  have hsum := (((hφ.add ((hR.sub (tendsto_const_nhds (x := γ))).const_mul (k : ℝ))).add
    (hV.const_mul (1 - α))).sub h.threshold).sub hLL
  simp only [sub_self, mul_zero, add_zero] at hsum
  refine hsum.congr (fun i => ?_)
  have hcoef : 0 < (k : ℝ) / α := div_pos (by exact_mod_cast hk) hα
  have hϕ : 0 < firstCritical (z i) := firstCritical_pos (hz.2.1 i)
  rw [hs i, Real.log_mul (by positivity) (Real.rpow_pos_of_pos (hv0 i) _).ne',
    Real.log_mul (mul_pos hcoef hϕ).ne' (Real.exp_ne_zero _), Real.log_mul hcoef.ne' hϕ.ne',
    Real.log_exp, Real.log_rpow (hv0 i)]
  change _ = _
  simp only [Function.comp_apply, logarithmicSlopeProfile, caIndexLog, R]
  ring

theorem ca_supporting_margin_conservation_of_threshold_scales {a c : ℕ → ℕ} {z : ℕ → ℝ}
    {k : ℕ} {α γ : ℝ} (hk : 0 < k) (hα : 0 < α) (ha : CATailEnumeration a)
    (hc : CAContactIndices k α a c) (hz : SharedThresholdCoordinates a z)
    (h : CAThresholdScales a z γ) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ *
      ∑ i ∈ Finset.range N, supportingMargin (caX α a) (caY k a) (i + 1)) atTop (𝓝 α) :=
  ca_supporting_margin_conservation_of_slope_profile hk hα ha hc
    (ca_log_slope_asymptotic_of_threshold_scales hk hα ha hz h)

end

end CAFrequency
