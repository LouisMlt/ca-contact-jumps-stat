import PaperIII.CleanExpansion
import PaperIII.ChordLimit
import PaperIII.FaceAffineIdentity
import PaperIII.CriticalTransfer

open Filter Set CAFrequency FixedLevelFaithful
open scoped Topology BigOperators
namespace PaperIII
noncomputable section

private theorem offset_top {ι : Type*} {l : Filter ι} {u : ι → ℕ}
    (hu : Tendsto u l atTop) (j : ℕ) : Tendsto (fun i => u i+j) l atTop :=
  (tendsto_add_atTop_nat j).comp hu

/-- All horizontal widths on a fixed clean block have the same leading term. -/
theorem tendsto_clean_width_normalized {ι : Type*} {l : Filter ι}
    {a : ℕ → ℕ} {z : ℕ → ℝ} {γ κ : ℝ} {f : ℝ → ℝ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hf : Regular f)
    (hc : Tendsto (curvature f) atTop (𝓝 κ)) {u : ι → ℕ} (hu : Tendsto u l atTop)
    (j : ℕ) (hclean : ∀ᶠ i in l, ∃ p, FreshPrimeEdge a (u i+j) p) :
    Tendsto (fun i => (abscissa f a (u i+j+1) - abscissa f a (u i+j)) /
      (deriv f (time a (u i)) * Real.log (z (u i)))) l (𝓝 1) := by
  let t (j : ℕ) (i : ι) := time a (u i+j)
  let d (j : ℕ) (i : ι) := Real.log (z (u i+j))
  have td (j : ℕ) (i : ι) : 0 < t j i := start_pos.trans_le (time_ge ha _)
  have dp (j : ℕ) (i : ι) : 0 < d j i := Real.log_pos (hz.2.1 _)
  have zp (j : ℕ) (i : ι) : 0 < z (u i+j) := zero_lt_one.trans (hz.2.1 _)
  have tTop (j : ℕ) : Tendsto (t j) l atTop := (time_top ha).comp (offset_top hu j)
  have htZ (j : ℕ) : Tendsto (fun i => t j i / z (u i+j)) l (𝓝 1) :=
    (tendsto_log_ca_state_div_threshold ha hz.2.1 hsc).comp (offset_top hu j)
  have hdZ : Tendsto (fun i => d j i / z (u i+j)) l (𝓝 0) := by
    have H : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact H.comp ((tendsto_threshold_atTop hz hsc).comp (offset_top hu j))
  have hdt : Tendsto (fun i => d j i / t j i) l (𝓝 0) := by
    have H := hdZ.div (htZ j) one_ne_zero
    rw [zero_div] at H
    exact H.congr fun i => div_div_div_cancel_right₀ (zp j i).ne' _ _
  have hdself : Tendsto (fun i => d j i / d j i) l (𝓝 1) :=
    tendsto_const_nhds.congr (fun i => (div_self (dp j i).ne').symm)
  have hmean := (tendsto_adjacent_mean_derivatives hf hc (tTop j)
    (Eventually.of_forall (dp j)) (Eventually.of_forall (dp j)) hdt hdself).1
  have hderiv : Tendsto (fun i => deriv f (t j i) / deriv f (t 0 i)) l (𝓝 1) := by
    by_cases hj : j = 0
    · subst j
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tTop 0).eventually_gt_atTop start] with i hi
      exact (div_self (hf.pos _ hi).ne').symm
    · have hrat := (tendsto_threshold_ratio hz hsc j).comp hu
      have H := ((htZ j).mul hrat).div (htZ 0) one_ne_zero
      simp only [one_mul, div_one] at H
      have h := H.congr (f₂ := fun i => t j i / t 0 i) fun i => by
        change (t j i / z (u i+j) * (z (u i+j) / z (u i))) /
          (t 0 i / z (u i)) = t j i / t 0 i
        field_simp [(td 0 i).ne', (zp j i).ne', (zp 0 i).ne']
        exact mul_div_cancel_right₀ _ (zp 0 i).ne'
      exact tendsto_deriv_ratio hf hc (tTop 0)
        (Eventually.of_forall fun i => time_strict ha (by omega)) h
  have hdRat : Tendsto (fun i => d j i / d 0 i) l (𝓝 1) := by
    simpa only [Function.comp_def, d, Nat.add_zero] using (tendsto_logThreshold_ratio hz hsc j).comp hu
  have H := (hmean.mul hderiv).mul hdRat
  simp only [one_mul] at H
  refine H.congr' ?_
  filter_upwards [hclean, (tTop 0).eventually_gt_atTop start, (tTop j).eventually_gt_atTop start]
    with i hi h0 hj
  obtain ⟨p,hp⟩ := hi
  change (meanDerivative f (t j i) (d j i) / deriv f (t j i) *
      (deriv f (t j i) / deriv f (t 0 i))) * (d j i / d 0 i) = _
  rw [abscissa, abscissa, freshPrimeEdge_log_width ha hz hp]
  change _ = (f (t j i + d j i) - f (t j i)) / (deriv f (t 0 i) * d 0 i)
  unfold meanDerivative
  field_simp [(hf.pos _ hj).ne', (hf.pos _ h0).ne', (dp j i).ne', (dp 0 i).ne']

/-- The ratio of any two specified widths on a fixed clean block tends to one. -/
theorem tendsto_clean_width_ratio {ι : Type*} {l : Filter ι}
    {a : ℕ → ℕ} {z : ℕ → ℝ} {γ κ : ℝ} {f : ℝ → ℝ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hf : Regular f)
    (hc : Tendsto (curvature f) atTop (𝓝 κ)) {u : ι → ℕ} (hu : Tendsto u l atTop)
    (j j' : ℕ) (hclean : ∀ᶠ i in l, ∃ p, FreshPrimeEdge a (u i+j) p)
    (hclean' : ∀ᶠ i in l, ∃ p, FreshPrimeEdge a (u i+j') p) :
    Tendsto (fun i => (abscissa f a (u i+j+1) - abscissa f a (u i+j)) /
      (abscissa f a (u i+j'+1) - abscissa f a (u i+j'))) l (𝓝 1) := by
  have H := (tendsto_clean_width_normalized ha hz hsc hf hc hu j hclean).div
    (tendsto_clean_width_normalized ha hz hsc hf hc hu j' hclean') one_ne_zero
  rw [div_one] at H
  refine H.congr' ?_
  filter_upwards [((time_top ha).comp hu).eventually_gt_atTop start] with i hi
  exact div_div_div_cancel_right₀ (mul_pos (hf.pos _ hi) (Real.log_pos (hz.2.1 _))).ne' _ _

theorem tendsto_scaled_vertex_weight {ι : Type*} {l : Filter ι} {u : ι → ℕ}
    {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ} (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hu : Tendsto u l atTop) (m : ℕ) :
    Tendsto (fun i => ((u i+m : ℕ) + 1 : ℝ) * (Real.log (z (u i)) / z (u i))) l (𝓝 1) := by
  have H := ((ca_threshold_index_asymptotic_of_threshold_scales hz.2.1 hsc).comp hu).inv₀ one_ne_zero
  rw [inv_one] at H
  have hR := ((tendsto_inv_atTop_zero.comp
    ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hu)).const_mul ((m : ℝ)+1)).const_add 1
  simp only [mul_zero, add_zero] at hR
  have h := H.mul hR
  rw [one_mul] at h
  refine h.congr' ?_
  filter_upwards [hu.eventually_gt_atTop 0] with i hi
  simp only [Function.comp_apply, Nat.cast_add]
  have h0 := zero_lt_one.trans (hz.2.1 (u i))
  field_simp [h0.ne', (Real.log_pos (hz.2.1 (u i))).ne', (Nat.cast_pos.mpr hi).ne']
  ring

/-- The limit in (14) along a sequence of clean windows with a convergent
bounded vector of gaps. -/
theorem tendsto_clean_face_margin {a : ℕ → ℕ} {z : ℕ → ℝ} {γ κ K : ℝ} {k m n : ℕ} {f : ℝ → ℝ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z) (hsc : CAThresholdScales a z γ)
    (hk : 0 < k) (hf : Regular f) (hc : Tendsto (curvature f) atTop (𝓝 κ))
    (hm : 0 < m) (hn : 0 < n) (hK : 0 ≤ K) {u : ℕ → ℕ} (hu : Tendsto u atTop atTop)
    (hclean : ∀ i, SimplePrimeRun a (m+n) (u i))
    (hbound : ∀ i j, thresholdGapBlock z (m+n-1) (u i) j ≤ K)
    {g : Fin (m+n-1) → ℝ} (hg : Tendsto (fun i => thresholdGapBlock z (m+n-1) (u i)) atTop (𝓝 g))
    (hfaces : ∀ i, AdjacentContacts (abscissa f a) (caY k a) (u i) (u i+m) ∧
      AdjacentContacts (abscissa f a) (caY k a) (u i+m) (u i+m+n)) :
    Tendsto (fun i => margin (abscissa f a) (caY k a) (u i+m)) atTop (𝓝 (faceAffine m n κ g)) := by
  let x := abscissa f a
  let y := caY k a
  let S := edgeSlope x y
  let h (i : ℕ) := Real.log (z (u i)) / z (u i)
  have hx : StrictMono x := abscissa_strict ha hf
  have hy : StrictMono y := caY_strictMono ha hk
  have hS (i : ℕ) : 0 < S i := secant_pos hx hy (Nat.lt_succ_self _)
  have hh : Tendsto h atTop (𝓝 0) := by
    have H : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact H.comp ((tendsto_threshold_atTop hz hsc).comp hu)
  have hpos (i : ℕ) : 0 < h i :=
    div_pos (Real.log_pos (hz.2.1 _)) (zero_lt_one.trans (hz.2.1 _))
  have hstep (j : ℕ) (hj : j+1 < m+n) :
      Tendsto (fun i => Real.log (S (u i+j+1) / S (u i+j)) / h i) atTop
        (𝓝 (κ - g ⟨j, by omega⟩)) := by
    have hrun (i : ℕ) : SimplePrimeRun a 2 (u i+j) := by
      intro l hl
      simpa [Nat.add_assoc] using hclean i (j+l) (show j+l < m+n by omega)
    have hgap (i : ℕ) : thresholdGaps z (u i+j) ≤ K := hbound i ⟨j,by omega⟩
    have H := tendsto_clean_pair_expansion ha hz hsc hk hf hc hK (offset_top hu j)
      (Eventually.of_forall hrun) (Eventually.of_forall hgap)
    have hcurv := hc.comp ((tendsto_threshold_atTop hz hsc).comp (offset_top hu j))
    have hg' := (tendsto_pi_nhds.mp hg) ⟨j,by omega⟩
    have H' := H.add (hcurv.sub hg')
    rw [zero_add] at H'
    have hcore : Tendsto (fun i => z (u i+j) / Real.log (z (u i+j)) *
      Real.log (S (u i+j+1) / S (u i+j))) atTop (𝓝 (κ-g ⟨j,by omega⟩)) :=
      H'.congr (fun i => by
        change (_ - (curvature f (z (u i+j)) - thresholdGaps z (u i+j))) +
          (curvature f (z (u i+j)) - thresholdGaps z (u i+j)) = _
        rw [sub_add_cancel])
    have hzrat := ((tendsto_threshold_ratio hz hsc j).comp hu).inv₀ one_ne_zero
    simp only [inv_one] at hzrat
    have hlrat := (tendsto_logThreshold_ratio hz hsc j).comp hu
    have H'' := hcore.mul (hzrat.mul hlrat)
    simp only [mul_one] at H''
    refine H''.congr (fun i => ?_)
    have hz0 := (zero_lt_one.trans (hz.2.1 (u i))).ne'
    have hzj := (zero_lt_one.trans (hz.2.1 (u i+j))).ne'
    have hL0 := (Real.log_pos (hz.2.1 (u i))).ne'
    have hLj := (Real.log_pos (hz.2.1 (u i+j))).ne'
    dsimp [h]
    field_simp [hz0, hzj, hL0, hLj]
  have hlog (j : ℕ) (hj : j < m+n) :
      Tendsto (fun i => Real.log (S (u i+j) / S (u i)) / h i) atTop (𝓝 (gapProfile κ g j)) := by
    induction j with
    | zero => simp [gapProfile, div_self (hS _).ne']
    | succ j ih =>
        have hj' : j < m+n-1 := by omega
        have hrec : gapProfile κ g (j+1) = gapProfile κ g j + (κ-g ⟨j,hj'⟩) := by
          simp [gapProfile,Finset.sum_range_succ,hj']
        rw [hrec]
        refine ((ih (by omega)).add (hstep j hj)).congr (fun i => ?_)
        simp only [Real.log_div (hS _).ne' (hS _).ne', ← Nat.add_assoc]
        ring
  have hw : ∀ᶠ i in atTop, 0 < deriv f (time a (u i)) * Real.log (z (u i)) :=
    ((time_top ha).comp hu).eventually_gt_atTop start |>.mono fun i hi =>
      mul_pos (hf.pos _ hi) (Real.log_pos (hz.2.1 _))
  rw [faceAffine_eq_gapProfile_means hm hn]
  exact tendsto_margin_of_adjacent_log_edges hx hy hm hn u hw
    (Eventually.of_forall fun _ => hS _) hh (Eventually.of_forall hpos)
    (tendsto_scaled_vertex_weight hz hsc hu m)
    (fun j hj => tendsto_clean_width_normalized ha hz hsc hf hc hu j
      (Eventually.of_forall fun i => by
        obtain ⟨p,hp⟩ := hclean i j hj
        exact ⟨p,hp.1⟩))
    hlog (Eventually.of_forall hfaces)

/-- Compactness turns the fixed-window limits into the uniform error
required by Theorem 6. The block length and gap box are held fixed. -/
theorem ca_shortFaceExpansion {a : ℕ → ℕ} {z : ℕ → ℝ} {γ κ : ℝ} {k : ℕ} {f : ℝ → ℝ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z) (hsc : CAThresholdScales a z γ)
    (hk : 0 < k) (hf : Regular f) (hc : Tendsto (curvature f) atTop (𝓝 κ)) :
    ShortFaceExpansion a z (abscissa f a) (caY k a) κ := by
  classical
  intro m n hm hn K hK δ hδ
  by_contra h
  rw [eventually_atTop] at h
  push Not at h
  choose u hu hrun hbox hL hR herr using h
  have huTop : Tendsto u atTop atTop := tendsto_atTop_mono hu tendsto_id
  let v (i : ℕ) := thresholdGapBlock z (m+n-1) (u i)
  let box : Set (Fin (m+n-1) → ℝ) := Set.pi univ (fun _ => Icc 0 K)
  have hcompact : IsCompact box := by
    convert (isCompact_pi_infinite (fun _ : Fin (m+n-1) => isCompact_Icc (a := (0 : ℝ)) (b := K))) using 1
    ext d
    simp [box, Pi.le_def, forall_and]
  have hv (i : ℕ) : v i ∈ box := by
    intro j _
    exact ⟨thresholdGaps_nonneg hz.1 hz.2.1 _, hbox i j⟩
  obtain ⟨g,_,σ,hσ,hlim⟩ := hcompact.tendsto_subseq hv
  have hmargin := tendsto_clean_face_margin ha hz hsc hk hf hc hm hn hK.le
    (huTop.comp hσ.tendsto_atTop) (fun i => hrun (σ i)) (fun i => hbox (σ i))
    hlim (fun i => ⟨hL (σ i),hR (σ i)⟩)
  have hcont : Continuous (faceAffine m n κ) := by
    unfold faceAffine
    exact continuous_finsetSum _ fun j _ =>
      continuous_const.mul ((continuous_apply j).sub continuous_const)
  have hgap := hcont.continuousAt.tendsto.comp hlim
  have hnear := (hmargin.sub hgap).eventually (Metric.ball_mem_nhds _ hδ)
  rw [sub_self] at hnear
  obtain ⟨i,hi⟩ := hnear.exists
  exact (herr (σ i)).not_gt (by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, v, Function.comp_apply] using hi)

theorem ca_density_zero_of_margin_and_slab {a : ℕ → ℕ} {z : ℕ → ℝ} {γ κ : ℝ}
    {k B : ℕ} {f : ℝ → ℝ} (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hB : ClassicalCAMaxMultiplicityBound B) (hsc : CAThresholdScales a z γ)
    (hpnt : PrimeRankAsymptotic) (hk : 0 < k) (hf : Regular f)
    (hc : Tendsto (curvature f) atTop (𝓝 κ))
    (hm : Tendsto (prefixMean (margin (abscissa f a) (caY k a))) atTop (𝓝 0))
    (hslab : PrimeSlabAntiConcentration) :
    Tendsto (density (abscissa f a) (caY k a)) atTop (𝓝 0) :=
  density_zero_of_slab_and_expansion ha hz hB hsc hpnt (abscissa_strict ha hf) hm hslab
    (ca_shortFaceExpansion ha hz hsc hk hf hc)

theorem ca_critical_density_zero_of_slab {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ}
    {k B : ℕ} {f : ℝ → ℝ} (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hB : ClassicalCAMaxMultiplicityBound B) (hsc : CAThresholdScales a z γ)
    (hpnt : PrimeRankAsymptotic) (hk : 0 < k) (hf : Regular f)
    (hc : Tendsto (curvature f) atTop (𝓝 1)) (hslab : PrimeSlabAntiConcentration) :
    Tendsto (density (abscissa f a) (caY k a)) atTop (𝓝 0) :=
  ca_density_zero_of_margin_and_slab ha hz hB hsc hpnt hk hf hc
    (critical_margin_collapse ha hz hsc hk hf hc) hslab

end
end PaperIII
