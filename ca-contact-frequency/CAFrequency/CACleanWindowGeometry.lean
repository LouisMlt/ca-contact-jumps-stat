module

public import CAFrequency.CAThresholdGapLaw
public import CAFrequency.WeightedSecantLimit
public import Mathlib.Topology.MetricSpace.Sequences

@[expose] public section

open Filter Set FixedLevelFaithful
open scoped BigOperators Topology

namespace CAFrequency

noncomputable section

private theorem offset_tendsto_atTop {ι : Type*} {l : Filter ι} {u : ι → ℕ}
    (hu : Tendsto u l atTop) (j : ℕ) : Tendsto (fun n => u n + j) l atTop :=
  tendsto_atTop_mono (fun n => Nat.le_add_right (u n) j) hu

/-- Compact-gap comparison along any diverging sequence of clean windows
whose fixed vector of normalized gaps converges. `A` is the discrete slope
profile of the integrated walk, with the first slope set to zero. -/
theorem tendsto_ca_clean_window_margin {ι : Type*} {l : Filter ι}
    {a : ℕ → ℕ} {z : ℕ → ℝ} {γ α K : ℝ} {k : ℕ} (R : ℕ)
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hk : 0 < k) (hα : 0 < α)
    {u : ι → ℕ} (hu : Tendsto u l atTop) {p : ι → ℕ → ℕ} (g : ℕ → ℝ)
    (hclean : ∀ n j, j < 2 * (R + 1) → FreshPrimeEdge a (u n + j) (p n j))
    (hbound : ∀ n j, j + 1 < 2 * (R + 1) → thresholdGaps z (u n + j) ≤ K)
    (hgap : ∀ j, j + 1 < 2 * (R + 1) →
      Tendsto (fun n => thresholdGaps z (u n + j)) l (𝓝 (g j))) :
    let A (j : ℕ) := ∑ d ∈ Finset.range j, (1 - α - g d)
    Tendsto (fun n => localSignedSupportingMargin (caX α a) (caY k a) R (u n + (R + 1))) l
      (𝓝 (Finset.univ.inf' (Finset.univ_nonempty (α := Fin (R + 1)))
          (fun j => (∑ d ∈ Finset.range (R + 1 - j.val), A (j.val + d)) / (R + 1 - j.val : ℕ)) -
        Finset.univ.sup' (Finset.univ_nonempty (α := Fin (R + 1)))
          (fun j => (∑ d ∈ Finset.range (j.val + 1), A (R + 1 + d)) / (j.val + 1 : ℕ)))) := by
  intro A
  let t (j : ℕ) (n : ι) := Real.log (a (u n + j) : ℝ)
  let h (n : ι) := Real.log (z (u n)) / z (u n)
  let S (j : ℕ) (n : ι) := caSlope k α a (u n + j)
  have hx := caX_strictMono ha hα
  have hy := caY_strictMono ha hk
  have hS (j : ℕ) (n : ι) : 0 < S j n := secant_pos hx hy (Nat.lt_succ_self _)
  have hT (j : ℕ) (n : ι) : 0 < t j n :=
    Real.log_pos (by exact_mod_cast (show 1 < a (u n + j) by
      have := (tail_state_allowed ha (u n + j)).2; omega))
  have hZ (j : ℕ) (n : ι) : 0 < z (u n + j) := zero_lt_one.trans (hz.2.1 _)
  have hL (j : ℕ) (n : ι) : 0 < Real.log (z (u n + j)) := Real.log_pos (hz.2.1 _)
  have hZ0 (n : ι) : 0 < z (u n) := zero_lt_one.trans (hz.2.1 _)
  have hL0 (n : ι) : 0 < Real.log (z (u n)) := Real.log_pos (hz.2.1 _)
  have hP (n : ι) (j : ℕ) (hj : j < 2 * (R + 1)) : z (u n + j) = p n j :=
    threshold_eq_prime_of_freshPrimeEdge ha hz (hclean n j hj)
  have hzTop : Tendsto z atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_logThreshold_atTop hsc)).congr
      (fun i => Real.exp_log (zero_lt_one.trans (hz.2.1 i)))
  have hzp (j : ℕ) : Tendsto (fun n => z (u n + j)) l atTop := hzTop.comp (offset_tendsto_atTop hu j)
  have hlogzp (j : ℕ) : Tendsto (fun n => Real.log (z (u n + j))) l atTop :=
    Real.tendsto_log_atTop.comp (hzp j)
  have hzerr (j : ℕ) : Tendsto (fun n => Real.log (z (u n + j)) - Real.log (z (u n))) l (𝓝 0) :=
    (tendsto_logThreshold_offset_sub hsc j).comp hu
  have hzratio (j : ℕ) : Tendsto (fun n => z (u n + j) / z (u n)) l (𝓝 1) := by
    have H := Real.continuous_exp.continuousAt.tendsto.comp (hzerr j)
    rw [Real.exp_zero] at H
    exact H.congr (fun n => by
      simp only [Function.comp_apply, ← Real.log_div (hZ j n).ne' (hZ0 n).ne',
        Real.exp_log (div_pos (hZ j n) (hZ0 n))])
  have hlratio (j : ℕ) : Tendsto (fun n => Real.log (z (u n + j)) / Real.log (z (u n))) l (𝓝 1) := by
    have H := ((hzerr j).div_atTop (hlogzp 0)).const_add (1 : ℝ)
    rw [add_zero] at H
    refine H.congr (fun n => ?_)
    dsimp
    field_simp [(hL0 n).ne']
    ring
  have htz (j : ℕ) : Tendsto (fun n => t j n / z (u n + j)) l (𝓝 1) :=
    (tendsto_log_ca_state_div_threshold ha hz.2.1 hsc).comp (offset_tendsto_atTop hu j)
  have htratio (j : ℕ) : Tendsto (fun n => t j n / t 0 n) l (𝓝 1) := by
    have H := ((htz j).mul (hzratio j)).div (htz 0) one_ne_zero
    simp only [one_mul, div_one] at H
    refine H.congr (fun n => ?_)
    dsimp
    field_simp [(hZ j n).ne', (hZ0 n).ne', (hT 0 n).ne']
  have hh : Tendsto h l (𝓝 0) := by
    have H : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact H.comp (hzTop.comp hu)
  have hpos (n : ι) : 0 < h n := div_pos (hL 0 n) (hZ 0 n)
  have hbase : Tendsto (fun n => Real.log (z (u n)) / t 0 n) l (𝓝 0) := by
    have H := hh.div (htz 0) one_ne_zero
    rw [zero_div] at H
    exact H.congr (fun n => by
      change (Real.log (z (u n)) / z (u n)) / (t 0 n / z (u n)) = _
      field_simp [(hZ0 n).ne', (hT 0 n).ne'])
  have hwidth (j : ℕ) (hj : j < 2 * (R + 1)) : Tendsto (fun n =>
      (caX α a (u n + j + 1) - caX α a (u n + j)) / (caX α a (u n + 1) - caX α a (u n))) l (𝓝 1) := by
    exact tendsto_ca_clean_width_ratio ha hα
      (fun n => (hclean n 0 (by omega)).1) (fun n => (hclean n j hj).1)
      (fun n => (hclean n 0 (by omega)).2.2) (fun n => (hclean n j hj).2.2)
      (by simp_rw [← hP _ 0 (by omega)]; exact hbase)
      (by simp_rw [← hP _ 0 (by omega), ← hP _ j hj]; exact hlratio j) (htratio j)
  have hscale : Tendsto (fun n => ((u n + (R + 1) : ℕ) : ℝ) * h n) l (𝓝 1) := by
    have H := ((ca_threshold_index_asymptotic_of_threshold_scales hz.2.1 hsc).comp hu).inv₀ one_ne_zero
    rw [inv_one] at H
    have H' := tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hu)
    have B := H.add ((H'.mul H).const_mul ((R + 1 : ℕ) : ℝ))
    simp only [zero_mul, mul_zero, add_zero] at B
    refine B.congr' ?_
    filter_upwards [hu.eventually_ge_atTop 1] with n hn
    have hn0 : (u n : ℝ) ≠ 0 := by exact_mod_cast (show u n ≠ 0 by omega)
    simp only [h, Function.comp_apply, Nat.cast_add]
    field_simp [hn0, (hZ0 n).ne', (hL0 n).ne']
  have hpair (j : ℕ) (hj : j + 1 < 2 * (R + 1)) :
      Tendsto (fun n => Real.log (S (j + 1) n / S j n) / h n) l (𝓝 (1 - α - g j)) := by
    have hpg (n : ι) : (p n (j + 1) : ℝ) - p n j ≤ K * Real.log (p n j : ℝ) := by
      rw [← hP n (j + 1) hj, ← hP n j (by omega), ← Nat.add_assoc]
      exact (div_le_iff₀ (hL j n)).mp (hbound n j hj)
    have hrel := tendsto_clean_pair_log_slope_expansion hk hα
      (fun n => by exact_mod_cast (hclean n j (by omega)).1.one_lt)
      (fun n => by rw [← hP n j (by omega), ← hP n (j + 1) hj]; exact hz.1 (by omega)) (hT j)
      (by simp_rw [← hP _ j (by omega)]; exact hzp j)
      (by simp_rw [← hP _ j (by omega)]; exact htz j) hpg
    have hd := hrel.add ((tendsto_const_nhds (x := 1 - α)).sub (hgap j hj))
    simp only [zero_add] at hd
    have hd' : Tendsto (fun n => (z (u n + j) / Real.log (z (u n + j))) *
        Real.log (S (j + 1) n / S j n)) l (𝓝 (1 - α - g j)) := by
      refine hd.congr (fun n => ?_)
      have hc := ca_clean_pair_log_slope_change ha hk hα (hclean n j (by omega)).1 (hclean n (j + 1) hj).1
        (hclean n j (by omega)).2.1 (by simpa only [Nat.add_assoc] using (hclean n (j + 1) hj).2.1)
        (hclean n j (by omega)).2.2 (by simpa only [Nat.add_assoc] using (hclean n (j + 1) hj).2.2)
      have hgExact : thresholdGaps z (u n + j) =
          ((p n (j + 1) : ℝ) - p n j) / Real.log (p n j : ℝ) := by
        unfold thresholdGaps
        rw [Nat.add_assoc, hP n (j + 1) hj, hP n j (by omega)]
      rw [hgExact]
      simp only [S, ← Nat.add_assoc, hc, t, hP n j (by omega)]
      ring
    have H := hd'.mul ((hlratio j).div (hzratio j) one_ne_zero)
    simp only [div_one, mul_one] at H
    refine H.congr (fun n => ?_)
    dsimp [h]
    field_simp [(hZ j n).ne', (hZ0 n).ne', (hL0 n).ne', (hL j n).ne']
  have hlog (j : ℕ) (hj : j < 2 * (R + 1)) :
      Tendsto (fun n => Real.log (S j n / S 0 n) / h n) l (𝓝 (A j)) := by
    induction j with
    | zero => simp [A, div_self (hS 0 _).ne', tendsto_const_nhds]
    | succ j ih =>
      rw [show A (j + 1) = A j + (1 - α - g j) by exact Finset.sum_range_succ ..]
      refine ((ih (by omega)).add (hpair j hj)).congr (fun n => ?_)
      simp only [Real.log_div (hS _ _).ne' (hS _ _).ne']
      ring
  exact tendsto_localSignedSupportingMargin_of_log_edges hx hy R u
    (Eventually.of_forall fun n => sub_pos.mpr (hx (Nat.lt_succ_self (u n))))
    (Eventually.of_forall (hS 0)) hh (Eventually.of_forall hpos) hscale hwidth hlog

def localGapCount (R : ℕ) : ℕ := 2 * R + 1

/-- Finite integrated-walk margin with unit widths, taken at the middle
vertex of the window. The gaps are ordered from the first to last edge. -/
def unitWidthWindowMargin (δ : ℝ) (R : ℕ) (g : Fin (localGapCount R) → ℝ) : ℝ :=
  let A (j : ℕ) := ∑ d ∈ Finset.range j, (δ - if hd : d < localGapCount R then g ⟨d, hd⟩ else 0)
  Finset.univ.inf' (Finset.univ_nonempty (α := Fin (R + 1)))
    (fun j => (∑ d ∈ Finset.range (R + 1 - j.val), A (j.val + d)) / (R + 1 - j.val : ℕ)) -
  Finset.univ.sup' (Finset.univ_nonempty (α := Fin (R + 1)))
    (fun j => (∑ d ∈ Finset.range (j.val + 1), A (R + 1 + d)) / (j.val + 1 : ℕ))

theorem continuous_unitWidthWindowMargin (δ : ℝ) (R : ℕ) :
    Continuous (unitWidthWindowMargin δ R) := by
  let A (j : ℕ) (g : Fin (localGapCount R) → ℝ) :=
    ∑ d ∈ Finset.range j, (δ - if hd : d < localGapCount R then g ⟨d, hd⟩ else 0)
  have hA (j : ℕ) : Continuous (A j) := by
    apply continuous_finsetSum
    intro d _
    apply continuous_const.sub
    by_cases hd : d < localGapCount R
    · simpa only [dite_eq_left hd] using (continuous_apply (A := fun _ => ℝ) (⟨d, hd⟩ : Fin _))
    · simpa only [dite_eq_right hd] using (continuous_const (y := (0 : ℝ)))
  apply Continuous.sub
  · apply Continuous.finset_inf'_apply
    intro j _
    exact (continuous_finsetSum _ (fun d _ => hA (j.val + d))).div_const _
  · apply Continuous.finset_sup'_apply
    intro j _
    exact (continuous_finsetSum _ (fun d _ => hA (R + 1 + d))).div_const _

/-- Uniform compact-gap comparison at a fixed radius in the genuine CA
sequence. Only the local comparison uses clean windows. -/
theorem ca_clean_window_margin_uniform {a : ℕ → ℕ} {z : ℕ → ℝ} {γ α K : ℝ} {k : ℕ}
    (R : ℕ) (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hk : 0 < k) (hα : 0 < α) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, SimplePrimeRun a (2 * (R + 1)) i →
      (∀ j : Fin (localGapCount R), thresholdGapBlock z (localGapCount R) i j ≤ K) →
      |localSignedSupportingMargin (caX α a) (caY k a) R (i + (R + 1)) -
        unitWidthWindowMargin (1 - α) R (thresholdGapBlock z (localGapCount R) i)| ≤ ε := by
  classical
  by_contra h
  rw [eventually_atTop] at h
  push Not at h
  choose u hu hclean hbound herr using h
  have huInf : Tendsto u atTop atTop := tendsto_atTop_mono hu tendsto_id
  let v (n : ℕ) := thresholdGapBlock z (localGapCount R) (u n)
  let C : Set (Fin (localGapCount R) → ℝ) := pi univ (fun _ => Icc 0 K)
  have hc : IsCompact C := by
    convert (isCompact_pi_infinite (fun _ : Fin (localGapCount R) => isCompact_Icc (a := (0 : ℝ)) (b := K))) using 1
    ext v
    simp [C, Pi.le_def, forall_and]
  have hv (n : ℕ) : v n ∈ C := by
    intro j _
    exact ⟨thresholdGaps_nonneg hz.1 hz.2.1 _, hbound n j⟩
  obtain ⟨g, hg, σ, hσ, hgLim⟩ := hc.tendsto_subseq hv
  let w := u ∘ σ
  have hwin : ∀ n j, j < 2 * (R + 1) → ∃ p, FreshPrimeEdge a (w n + j) p := fun n j hj => by
    obtain ⟨p, hp⟩ := hclean (σ n) j hj
    exact ⟨p, hp.1⟩
  choose p hp using hwin
  let q (n j : ℕ) := if hj : j < 2 * (R + 1) then p n j hj else 0
  let g' (j : ℕ) := if hj : j < localGapCount R then g ⟨j, hj⟩ else 0
  have haLim := tendsto_ca_clean_window_margin (p := q) (u := w) R ha hz hsc hk hα (huInf.comp hσ.tendsto_atTop)
    g' (fun n j hj => by simpa only [q, dite_eq_left hj] using hp n j hj)
    (fun n j hj => hbound (σ n) ⟨j, by unfold localGapCount; omega⟩)
    (fun j hj => by
      have h' : j < localGapCount R := by unfold localGapCount; omega
      simpa only [g', dite_eq_left h', v, w, Function.comp_apply, thresholdGapBlock] using
        (tendsto_pi_nhds.mp hgLim) ⟨j, h'⟩)
  have hbLim := (continuous_unitWidthWindowMargin (1 - α) R).continuousAt.tendsto.comp hgLim
  change Tendsto _ atTop (𝓝 (unitWidthWindowMargin (1 - α) R g)) at haLim
  have hnear := (haLim.sub hbLim).eventually (Metric.ball_mem_nhds _ hε)
  rw [sub_self] at hnear
  obtain ⟨n, hn⟩ := hnear.exists
  exact (herr (σ n)).not_gt (by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, Function.comp_apply, w, v] using hn)

end

end CAFrequency
