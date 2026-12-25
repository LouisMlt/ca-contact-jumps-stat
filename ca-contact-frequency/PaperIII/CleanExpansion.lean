import PaperIII.LocalWidths
import CAFrequency.CAThresholdGapLaw

open Filter Set CAFrequency FixedLevelFaithful
open scoped Topology
namespace PaperIII
noncomputable section

theorem tendsto_threshold_atTop {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ}
    (hz : SharedThresholdCoordinates a z) (hsc : CAThresholdScales a z γ) :
    Tendsto z atTop atTop :=
  (Real.tendsto_exp_atTop.comp (tendsto_logThreshold_atTop hsc)).congr
    (fun i => Real.exp_log (zero_lt_one.trans (hz.2.1 i)))

theorem tendsto_threshold_ratio {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ}
    (hz : SharedThresholdCoordinates a z) (hsc : CAThresholdScales a z γ) (j : ℕ) :
    Tendsto (fun i => z (i+j) / z i) atTop (𝓝 1) := by
  have H := Real.continuous_exp.continuousAt.tendsto.comp
    (tendsto_logThreshold_offset_sub hsc j)
  rw [Real.exp_zero] at H
  refine H.congr (fun i => ?_)
  have h (m : ℕ) := zero_lt_one.trans (hz.2.1 m)
  simp only [Function.comp_apply, ← Real.log_div (h _).ne' (h i).ne',
    Real.exp_log (div_pos (h _) (h i))]

theorem tendsto_logThreshold_ratio {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ}
    (hz : SharedThresholdCoordinates a z) (hsc : CAThresholdScales a z γ) (j : ℕ) :
    Tendsto (fun i => Real.log (z (i+j)) / Real.log (z i)) atTop (𝓝 1) := by
  have H := ((tendsto_logThreshold_offset_sub hsc j).div_atTop
    (tendsto_logThreshold_atTop hsc)).const_add (1 : ℝ)
  rw [add_zero] at H
  refine H.congr (fun i => ?_)
  change 1 + (Real.log (z (i+j)) - Real.log (z i)) / Real.log (z i) = _
  field_simp [(Real.log_pos (hz.2.1 i)).ne']
  ring

theorem freshPrimeEdge_log_width {a : ℕ → ℕ} {z : ℕ → ℝ} {i p : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hp : FreshPrimeEdge a i p) :
    time a (i+1) = time a i + Real.log (z i) := by
  have ha0 : 0 < a i := by have := (tail_state_allowed ha i).2; omega
  rw [threshold_eq_prime_of_freshPrimeEdge ha hz hp, time, hp.2.2, Nat.cast_mul,
    Real.log_mul (by exact_mod_cast ha0.ne') (by exact_mod_cast hp.1.ne_zero)]
  rfl

private theorem edgeSlope_eq_div_meanDerivative {a : ℕ → ℕ} {f : ℝ → ℝ} {k i : ℕ}
    (ha : CATailEnumeration a) :
    edgeSlope (abscissa f a) (caY k a) i =
      caSlope k 1 a i / meanDerivative f (time a i) (time a (i+1) - time a i) := by
  have hgap := sub_pos.mpr (time_strict ha (Nat.lt_succ_self i))
  have hc : caX 1 a = time a := by ext j; simp [caX, X, time]
  rw [caSlope, hc]
  simp only [edgeSlope, secant, meanDerivative, abscissa, add_sub_cancel]
  exact (div_div_div_cancel_right₀ hgap.ne' _ _).symm

private theorem pair_linearPart {ι : Type*} {l : Filter ι} {k : ℕ} (hk : 0 < k)
    {p q t : ι → ℝ} (hp : ∀ i, 1 < p i) (hpq : ∀ i, p i ≤ q i) (ht : ∀ i, 0 < t i)
    (hpInf : Tendsto p l atTop) (htp : Tendsto (fun i => t i / p i) l (𝓝 1))
    {K : ℝ} (hK : 0 ≤ K) (hgap : ∀ᶠ i in l, q i - p i ≤ K * Real.log (p i)) :
    Tendsto (fun i => (p i / Real.log (p i)) * cleanPairLogSlopeChange k 1 (t i) (p i) (q i) +
      (q i-p i) / Real.log (p i)) l (𝓝 0) := by
  let Q (i : ι) := min (q i) (p i + K * Real.log (p i))
  have hQ (i : ι) : p i ≤ Q i :=
    le_min (hpq i) (le_add_of_nonneg_right (mul_nonneg hK (Real.log_pos (hp i)).le))
  have hQgap (i : ι) : Q i - p i ≤ K * Real.log (p i) := by
    have := min_le_right (q i) (p i+K*Real.log (p i))
    dsimp [Q]
    linarith
  have H := tendsto_clean_pair_log_slope_expansion hk zero_lt_one hp hQ ht hpInf htp hQgap
  refine H.congr' ?_
  filter_upwards [hgap] with i hi
  have he : Q i = q i := min_eq_left (by linarith)
  rw [he]
  ring

/-- The two-edge estimate only uses the two literal fresh-prime steps. -/
theorem tendsto_fresh_pair_expansion {ι : Type*} {l : Filter ι}
    {a : ℕ → ℕ} {z : ℕ → ℝ} {γ κ K : ℝ} {k : ℕ} {f : ℝ → ℝ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z) (hsc : CAThresholdScales a z γ)
    (hk : 0 < k) (hf : Regular f) (hc : Tendsto (curvature f) atTop (𝓝 κ))
    (hK : 0 ≤ K) {u : ι → ℕ} (hu : Tendsto u l atTop)
    (hclean : ∀ᶠ i in l, (∃ P, FreshPrimeEdge a (u i) P) ∧
      ∃ Q, FreshPrimeEdge a (u i+1) Q)
    (hgap : ∀ᶠ i in l, thresholdGaps z (u i) ≤ K) :
    Tendsto (fun i => (z (u i) / Real.log (z (u i))) *
      Real.log (edgeSlope (abscissa f a) (caY k a) (u i+1) /
        edgeSlope (abscissa f a) (caY k a) (u i)) -
      (curvature f (z (u i)) - thresholdGaps z (u i))) l (𝓝 0) := by
  let p (i : ι) := z (u i)
  let q (i : ι) := z (u i+1)
  let t (i : ι) := time a (u i)
  let d (i : ι) := Real.log (p i)
  let e (i : ι) := Real.log (q i)
  have hp0 (i : ι) : 0 < p i := zero_lt_one.trans (hz.2.1 _)
  have ht0 (i : ι) : 0 < t i := start_pos.trans_le (time_ge ha _)
  have hd0 (i : ι) : 0 < d i := Real.log_pos (hz.2.1 _)
  have he0 (i : ι) : 0 < e i := Real.log_pos (hz.2.1 _)
  have hpInf : Tendsto p l atTop := (tendsto_threshold_atTop hz hsc).comp hu
  have htInf : Tendsto t l atTop := (time_top ha).comp hu
  have htp : Tendsto (fun i => t i / p i) l (𝓝 1) :=
    (tendsto_log_ca_state_div_threshold ha hz.2.1 hsc).comp hu
  have hdp : Tendsto (fun i => d i / p i) l (𝓝 0) := by
    have H : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact H.comp hpInf
  have hdt : Tendsto (fun i => d i / t i) l (𝓝 0) := by
    have H := hdp.div htp one_ne_zero
    rw [zero_div] at H
    exact H.congr (fun i => div_div_div_cancel_right₀ (hp0 i).ne' _ _)
  have hed : Tendsto (fun i => e i / d i) l (𝓝 1) :=
    (tendsto_logThreshold_ratio hz hsc 1).comp hu
  have hg : ∀ᶠ i in l, q i - p i ≤ K * d i :=
    hgap.mono fun i hi => (div_le_iff₀ (hd0 i)).mp hi
  have hlin := pair_linearPart hk (p := p) (q := q) (t := t) (fun i => hz.2.1 (u i)) (fun i => hz.1 (Nat.le_succ (u i))) ht0 hpInf htp hK hg
  have hwidth := (tendsto_adjacent_mean_derivatives hf hc htInf
    (Eventually.of_forall hd0) (Eventually.of_forall he0) hdt hed).2.2
  have hscaled : Tendsto (fun i => (p i / d i) * (Real.log (meanDerivative f (t i) (d i)) -
      Real.log (meanDerivative f (t i+d i) (e i)))) l (𝓝 κ) := by
    have H := hwidth.mul (htp.inv₀ one_ne_zero)
    simp only [inv_one, mul_one] at H
    refine H.congr (fun i => ?_)
    field_simp [(hp0 i).ne', (hd0 i).ne', (ht0 i).ne']
  have H := (hlin.add hscaled).sub (hc.comp hpInf)
  rw [zero_add, sub_self] at H
  refine H.congr' ?_
  filter_upwards [hclean] with i hi
  obtain ⟨⟨P,hP⟩,⟨Q,hQ⟩⟩ := hi
  have hP' : p i = P := threshold_eq_prime_of_freshPrimeEdge ha hz hP
  have hQ' : q i = Q := threshold_eq_prime_of_freshPrimeEdge ha hz hQ
  have hpw := freshPrimeEdge_log_width ha hz hP
  have hqw := freshPrimeEdge_log_width ha hz hQ
  have hlinear := ca_clean_pair_log_slope_change ha hk zero_lt_one hP.1 hQ.1
    hP.2.1 hQ.2.1 hP.2.2 hQ.2.2
  have hratio : Real.log (caSlope k 1 a (u i+1) / caSlope k 1 a (u i)) =
      cleanPairLogSlopeChange k 1 (t i) (p i) (q i) := by
    rw [hP', hQ']
    exact hlinear
  have hsp (j : ℕ) : 0 < caSlope k 1 a j :=
    secant_pos (caX_strictMono ha zero_lt_one) (caY_strictMono ha hk) (Nat.lt_succ_self j)
  have hmd : 0 < meanDerivative f (t i) (d i) := meanDerivative_pos hf (time_ge ha _) (hd0 i)
  have hme : 0 < meanDerivative f (t i+d i) (e i) :=
    meanDerivative_pos hf ((time_ge ha (u i)).trans (le_add_of_nonneg_right (hd0 i).le)) (he0 i)
  have hW1 : time a (u i+1) - time a (u i) = d i := by rw [hpw]; dsimp [d,p]; ring
  have hW2 : time a (u i+1+1) - time a (u i+1) = e i := by rw [hqw]; dsimp [e,q]; ring
  have hre : Real.log (edgeSlope (abscissa f a) (caY k a) (u i+1) /
        edgeSlope (abscissa f a) (caY k a) (u i)) =
      cleanPairLogSlopeChange k 1 (t i) (p i) (q i) +
        (Real.log (meanDerivative f (t i) (d i)) - Real.log (meanDerivative f (t i+d i) (e i))) := by
    rw [edgeSlope_eq_div_meanDerivative ha, edgeSlope_eq_div_meanDerivative ha,
      hW1, hW2, show time a (u i+1) = t i+d i from hpw]
    rw [← hratio, Real.log_div (div_pos (hsp _) hme).ne' (div_pos (hsp _) hmd).ne',
      Real.log_div (hsp _).ne' hme.ne', Real.log_div (hsp _).ne' hmd.ne',
      Real.log_div (hsp _).ne' (hsp _).ne']
    ring
  change (p i / d i) * cleanPairLogSlopeChange k 1 (t i) (p i) (q i) + (q i-p i) / d i +
    (p i / d i) * (Real.log (meanDerivative f (t i) (d i)) -
      Real.log (meanDerivative f (t i+d i) (e i))) - curvature f (p i) =
    (p i / d i) * Real.log (edgeSlope (abscissa f a) (caY k a) (u i+1) /
      edgeSlope (abscissa f a) (caY k a) (u i)) - (curvature f (p i) - (q i-p i) / d i)
  rw [hre]
  ring


/-- Theorem 1 in filter form on consecutive simple first-prime events. -/
theorem tendsto_clean_pair_expansion {ι : Type*} {l : Filter ι}
    {a : ℕ → ℕ} {z : ℕ → ℝ} {γ κ K : ℝ} {k : ℕ} {f : ℝ → ℝ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z) (hsc : CAThresholdScales a z γ)
    (hk : 0 < k) (hf : Regular f) (hc : Tendsto (curvature f) atTop (𝓝 κ))
    (hK : 0 ≤ K) {u : ι → ℕ} (hu : Tendsto u l atTop)
    (hclean : ∀ᶠ i in l, SimplePrimeRun a 2 (u i))
    (hgap : ∀ᶠ i in l, thresholdGaps z (u i) ≤ K) :
    Tendsto (fun i => (z (u i) / Real.log (z (u i))) *
      Real.log (edgeSlope (abscissa f a) (caY k a) (u i+1) /
        edgeSlope (abscissa f a) (caY k a) (u i)) -
      (curvature f (z (u i)) - thresholdGaps z (u i))) l (𝓝 0) :=
  tendsto_fresh_pair_expansion ha hz hsc hk hf hc hK hu
    (hclean.mono fun _ hi => ⟨by
      obtain ⟨p,hp⟩ := hi 0 (by omega)
      exact ⟨p, by simpa only [Nat.add_zero] using hp.1⟩,
      by obtain ⟨q,hq⟩ := hi 1 (by omega); exact ⟨q,hq.1⟩⟩) hgap

theorem ca_fresh_pair_expansion_uniform {a : ℕ → ℕ} {z : ℕ → ℝ} {γ κ K : ℝ}
    {k : ℕ} {f : ℝ → ℝ} (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hk : 0 < k) (hf : Regular f)
    (hc : Tendsto (curvature f) atTop (𝓝 κ)) (hK : 0 < K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ((∃ P, FreshPrimeEdge a i P) ∧ ∃ Q, FreshPrimeEdge a (i+1) Q) →
      thresholdGaps z i ≤ K →
      |(z i / Real.log (z i)) * Real.log (edgeSlope (abscissa f a) (caY k a) (i+1) /
        edgeSlope (abscissa f a) (caY k a) i) -
      (curvature f (z i) - thresholdGaps z i)| ≤ ε := by
  classical
  by_contra h
  rw [eventually_atTop] at h
  push Not at h
  choose u hu hrun hgap herr using h
  have hu' : Tendsto u atTop atTop := tendsto_atTop_mono hu tendsto_id
  have H := tendsto_fresh_pair_expansion ha hz hsc hk hf hc hK.le hu'
    (Eventually.of_forall hrun) (Eventually.of_forall hgap)
  have he := H.eventually (Metric.ball_mem_nhds _ hε)
  obtain ⟨i,hi⟩ := he.exists
  exact (herr i).not_gt (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hi)

/-- The uniform statement in (1), with the manuscript's curvature term Kf(p). -/
theorem ca_clean_pair_expansion_uniform {a : ℕ → ℕ} {z : ℕ → ℝ} {γ κ K : ℝ}
    {k : ℕ} {f : ℝ → ℝ} (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hk : 0 < k) (hf : Regular f)
    (hc : Tendsto (curvature f) atTop (𝓝 κ)) (hK : 0 < K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, SimplePrimeRun a 2 i → thresholdGaps z i ≤ K →
      |(z i / Real.log (z i)) * Real.log (edgeSlope (abscissa f a) (caY k a) (i+1) /
        edgeSlope (abscissa f a) (caY k a) i) -
        (curvature f (z i) - thresholdGaps z i)| ≤ ε := by
  filter_upwards [ca_fresh_pair_expansion_uniform ha hz hsc hk hf hc hK hε] with i hi hrun
  obtain ⟨p,hp⟩ := hrun 0 (by omega)
  obtain ⟨q,hq⟩ := hrun 1 (by omega)
  exact hi ⟨⟨p, by simpa only [Nat.add_zero] using hp.1⟩,⟨q,hq.1⟩⟩

end
end PaperIII
