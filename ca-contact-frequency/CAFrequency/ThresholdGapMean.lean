module

public import CAFrequency.CAThresholdScales
public import CAFrequency.ContactSaturation
public import CAFrequency.CleanWindowLimit

@[expose] public section

open Filter
open scoped BigOperators Topology

namespace CAFrequency

noncomputable section

/-- Eventual comparison can lose only a vanishing amount in prefix means. -/
theorem eventually_prefixMean_le_of_eventually_le {f g : ℕ → ℝ}
    (h : ∀ᶠ i in atTop, f i ≤ g i) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, prefixMean f N ≤ prefixMean g N + ε := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 h
  let B := ∑ i ∈ Finset.range M, (f i - g i)
  have hsmall := (tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ)) (a := B)).eventually (Iio_mem_nhds hε)
  filter_upwards [eventually_ge_atTop M, hsmall] with N hN hsmallN
  change B / (N : ℝ) < ε at hsmallN
  have hs : ∑ i ∈ Finset.range N, (f i - g i) ≤ B := by
    rw [show N = M + (N - M) by omega, Finset.sum_range_add]
    have htail : (∑ i ∈ Finset.range (N - M), (f (M + i) - g (M + i))) ≤ 0 :=
      Finset.sum_nonpos fun i _ => sub_nonpos.mpr (hM _ (by omega))
    exact add_le_of_nonpos_right htail
  have hmean := mul_le_mul_of_nonneg_left hs (show 0 ≤ (N : ℝ)⁻¹ by positivity)
  change prefixMean (fun i => f i - g i) N ≤ (N : ℝ)⁻¹ * B at hmean
  rw [prefixMean_sub, mul_comm, ← div_eq_mul_inv] at hmean
  linarith

private theorem sum_range_consecutive_differences (F : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ Finset.range N, (F (i + 1) - F i)) = F N - F 0 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; ring

theorem ca_threshold_gap_empirical_mean_of_threshold_scales {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ}
    (hz : SharedThresholdCoordinates a z) (h : CAThresholdScales a z γ) :
    Tendsto (prefixMean (thresholdGaps z)) atTop (𝓝 1) := by
  let F (i : ℕ) := z i / Real.log (z i)
  let D (i : ℕ) := F (i + 1) - F i
  let g := thresholdGaps z
  have hlog0 (i : ℕ) : 0 < Real.log (z i) := Real.log_pos (hz.2.1 i)
  have hg (i : ℕ) : 0 ≤ g i := thresholdGaps_nonneg hz.1 hz.2.1 i
  have hmeanD : Tendsto (prefixMean D) atTop (𝓝 1) := by
    have h := (ca_threshold_index_asymptotic_of_threshold_scales hz.2.1 h).sub
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)) (a := F 0))
    rw [sub_zero] at h
    refine h.congr (fun N => ?_)
    rw [prefixMean, sum_range_consecutive_differences F N]
    dsimp [D, F]
    ring
  have hlogRatio (i : ℕ) : Real.log (z i) ≤ Real.log (z (i + 1)) :=
    Real.log_le_log (zero_lt_one.trans (hz.2.1 i)) (hz.1 (Nat.le_succ i))
  have hdiff (i : ℕ) :
      D i = (z (i + 1) - z i) / Real.log (z (i + 1)) -
        z i * (Real.log (z (i + 1)) - Real.log (z i)) /
          (Real.log (z i) * Real.log (z (i + 1))) := by
    dsimp [D, F]
    field_simp [(hlog0 i).ne', (hlog0 (i + 1)).ne']; ring
  have hupper (i : ℕ) : D i ≤ g i := by
    rw [hdiff]
    have ha : 0 ≤ z i * (Real.log (z (i + 1)) - Real.log (z i)) /
        (Real.log (z i) * Real.log (z (i + 1))) := div_nonneg
      (mul_nonneg (zero_lt_one.trans (hz.2.1 i)).le (sub_nonneg.mpr (hlogRatio i)))
      (mul_nonneg (hlog0 i).le (hlog0 (i + 1)).le)
    exact (sub_le_self _ ha).trans
      (div_le_div_of_nonneg_left (sub_nonneg.mpr (hz.1 (Nat.le_succ i))) (hlog0 i) (hlogRatio i))
  let B (i : ℕ) := (Real.log (z i) - 1) / Real.log (z (i + 1))
  have hlower (i : ℕ) : B i * g i ≤ D i := by
    have hlog := (log_ratio_gap_bounds (zero_lt_one.trans (hz.2.1 i))
      (zero_lt_one.trans (hz.2.1 (i + 1)))).2
    have hh := (le_div_iff₀ (zero_lt_one.trans (hz.2.1 i))).mp hlog
    rw [hdiff]
    calc
      B i * g i = (z (i + 1) - z i) / Real.log (z (i + 1)) -
        (z (i + 1) - z i) / (Real.log (z i) * Real.log (z (i + 1))) := by
          dsimp [B, g, thresholdGaps]
          field_simp [(hlog0 i).ne', (hlog0 (i + 1)).ne']
      _ ≤ _ := sub_le_sub_left (div_le_div_of_nonneg_right (by simpa only [mul_comm] using hh)
          (mul_nonneg (hlog0 i).le (hlog0 (i + 1)).le)) _
  have hB : Tendsto B atTop (𝓝 1) := by
    have hs : Tendsto (fun i : ℕ => i + 1) atTop atTop :=
      (strictMono_nat_of_lt_succ fun i => show i + 1 < (i + 1) + 1 by omega).tendsto_atTop
    have htop := (tendsto_logThreshold_atTop h).comp hs
    have hb := ((tendsto_logThreshold_succ_sub h).add (tendsto_const_nhds (x := (1 : ℝ)))).div_atTop htop
    have he := (tendsto_const_nhds (x := (1 : ℝ))).sub hb
    rw [sub_zero] at he
    refine he.congr (fun i => ?_)
    dsimp [B]
    field_simp [(hlog0 (i + 1)).ne']; ring
  refine Metric.tendsto_atTop.2 (fun ε hε => eventually_atTop.1 ?_)
  let η := ε / (4 * (1 + ε))
  have hη : 0 < η := by dsimp [η]; positivity
  have hbudget : η * (1 + ε) = ε / 4 := by
    dsimp [η]
    field_simp [show 1 + ε ≠ 0 by positivity]
  have hcomp : ∀ᶠ i in atTop, (1 - η) * g i ≤ D i := by
    filter_upwards [hB.eventually (Ioi_mem_nhds (show 1 - η < 1 by linarith))] with i hi
    exact (mul_le_mul_of_nonneg_right hi.le (hg i)).trans (hlower i)
  have hsmall := eventually_prefixMean_le_of_eventually_le hcomp (show 0 < ε / 4 by positivity)
  have hgood := hmeanD.eventually (Metric.ball_mem_nhds (1 : ℝ) (show 0 < ε / 4 by positivity))
  filter_upwards [hsmall, hgood] with N hs hv
  have hscale : prefixMean (fun i => (1 - η) * g i) N = (1 - η) * prefixMean g N := by
    simp only [prefixMean, ← Finset.mul_sum]
    ring
  rw [hscale] at hs
  change dist (prefixMean D N) 1 < ε / 4 at hv
  rw [Real.dist_eq, abs_lt] at hv ⊢
  have hlo := prefixMean_mono hupper N
  refine ⟨by linarith only [hlo, hv.1, hε], ?_⟩
  have hfactor : 0 < 1 - η := by
    have hle := mul_le_mul_of_nonneg_left (show 1 ≤ 1 + ε by linarith) hη.le
    rw [mul_one, hbudget] at hle
    have hη' : η < 1 / 4 := by
      apply (div_lt_iff₀ (show 0 < 4 * (1 + ε) by positivity)).mpr
      ring_nf
      linarith
    linarith
  have htarget : (1 - η) * prefixMean g N < (1 - η) * (1 + ε) := by
    rw [show (1 - η) * (1 + ε) = 1 + ε - η * (1 + ε) by ring, hbudget]
    linarith only [hs, hv.2, hε]
  linarith only [lt_of_mul_lt_mul_left htarget hfactor.le]

end

end CAFrequency
