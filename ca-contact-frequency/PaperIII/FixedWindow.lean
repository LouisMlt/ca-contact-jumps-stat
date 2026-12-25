import PaperIII.CleanFaces
import CAFrequency.CACleanWindowGeometry
import CAFrequency.EmpiricalTransfer

/-! Theorem 3 uses a fixed window and the manuscript's one-based vertex
weight. The model statistic is the same unit-width margin as in Paper II. -/
open Filter Set CAFrequency MeasureTheory
open scoped BigOperators Topology
namespace PaperIII
noncomputable section

/-- The radius is `R+1`. The manuscript vertex corresponding to index `i`
has weight `i+1`. -/
def windowSignedMargin (x y : ℕ → ℝ) (R i : ℕ) : ℝ :=
  ((i : ℝ)+1) * (Real.log (localLeftSecantInf x y R i) - Real.log (localRightSecantSup x y R i))

private theorem offset_top {ι : Type*} {l : Filter ι} {u : ι → ℕ}
    (hu : Tendsto u l atTop) (j : ℕ) : Tendsto (fun n => u n+j) l atTop :=
  tendsto_atTop_mono (fun n => Nat.le_add_right (u n) j) hu

private theorem tendsto_clean_window {ι : Type*} {l : Filter ι}
    {a : ℕ → ℕ} {z : ℕ → ℝ} {γ κ K : ℝ} {k : ℕ} {f : ℝ → ℝ} (R : ℕ)
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z) (hsc : CAThresholdScales a z γ)
    (hk : 0 < k) (hf : Regular f) (hc : Tendsto (curvature f) atTop (𝓝 κ))
    {u : ι → ℕ} (hu : Tendsto u l atTop) (g : Fin (localGapCount R) → ℝ)
    (hclean : ∀ n, SimplePrimeRun a (2*(R+1)) (u n))
    (hbox : ∀ n j, thresholdGapBlock z (localGapCount R) (u n) j ≤ K)
    (hg : Tendsto (fun n => thresholdGapBlock z (localGapCount R) (u n)) l (𝓝 g)) :
    Tendsto (fun n => windowSignedMargin (abscissa f a) (caY k a) R (u n+(R+1))) l
      (𝓝 (unitWidthWindowMargin κ R g)) := by
  let x := abscissa f a
  let y := caY k a
  let h (n : ι) := Real.log (z (u n))/z (u n)
  let s (j : ℕ) (n : ι) := edgeSlope x y (u n+j)
  let A (j : ℕ) := ∑ d ∈ Finset.range j, (κ-if hd : d < localGapCount R then g ⟨d,hd⟩ else 0)
  have hx := abscissa_strict ha hf
  have hy := caY_strictMono ha hk
  have hs (j : ℕ) (n : ι) : 0 < s j n := secant_pos hx hy (Nat.lt_succ_self _)
  have hz0 (i : ℕ) : 0 < z i := zero_lt_one.trans (hz.2.1 i)
  have hL (i : ℕ) : 0 < Real.log (z i) := Real.log_pos (hz.2.1 i)
  have hh : Tendsto h l (𝓝 0) := by
    have H : Tendsto (fun x : ℝ => Real.log x/x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact H.comp ((tendsto_threshold_atTop hz hsc).comp hu)
  have hseq (j : ℕ) (hj : j < 2*(R+1)) (n : ι) : ∃ p, FreshPrimeEdge a (u n+j) p := by
    obtain ⟨p,hp⟩ := hclean n j hj
    exact ⟨p,hp.1⟩
  have hwidth (j : ℕ) (hj : j < 2*(R+1)) : Tendsto (fun n =>
      (x (u n+j+1)-x (u n+j))/(x (u n+1)-x (u n))) l (𝓝 1) := by
    simpa only [Nat.add_zero] using tendsto_clean_width_ratio ha hz hsc hf hc hu j 0
      (Eventually.of_forall (hseq j hj)) (Eventually.of_forall (hseq 0 (by omega)))
  have hpair (j : ℕ) (hj : j+1 < 2*(R+1)) : Tendsto
      (fun n => Real.log (s (j+1) n/s j n)/h n) l
      (𝓝 (κ-if hd : j < localGapCount R then g ⟨j,hd⟩ else 0)) := by
    have hj' : j < localGapCount R := by unfold localGapCount; omega
    have hg' : Tendsto (fun n => thresholdGaps z (u n+j)) l (𝓝 (g ⟨j,hj'⟩)) :=
      (tendsto_pi_nhds.mp hg) ⟨j,hj'⟩
    have hb : ∀ᶠ n in l, thresholdGaps z (u n+j) ≤ max K 0 :=
      Eventually.of_forall fun n => (hbox n ⟨j,hj'⟩).trans (le_max_left ..)
    have hp := tendsto_fresh_pair_expansion ha hz hsc hk hf hc (le_max_right K 0) (offset_top hu j)
      (Eventually.of_forall fun n => ⟨hseq j (by omega) n,
        by simpa only [Nat.add_assoc] using hseq (j+1) hj n⟩) hb
    have hk' := hc.comp ((tendsto_threshold_atTop hz hsc).comp (offset_top hu j))
    have H := hp.add (hk'.sub hg')
    simp only [zero_add] at H
    have H' : Tendsto (fun n => (z (u n+j)/Real.log (z (u n+j))) *
        Real.log (s (j+1) n/s j n)) l (𝓝 (κ-g ⟨j,hj'⟩)) := by
      refine H.congr (fun n => ?_)
      simp only [Function.comp_apply, s, x, y, Nat.add_assoc, sub_add_cancel]
    have H'' := H'.mul (((tendsto_logThreshold_ratio hz hsc j).comp hu).div
      ((tendsto_threshold_ratio hz hsc j).comp hu) one_ne_zero)
    simp only [dite_eq_left hj']
    rw [div_one,mul_one] at H''
    refine H''.congr (fun n => ?_)
    dsimp [h]
    field_simp [(hz0 (u n+j)).ne',(hz0 (u n)).ne',(hL (u n+j)).ne',(hL (u n)).ne']
  have hprofile (j : ℕ) (hj : j < 2*(R+1)) :
      Tendsto (fun n => Real.log (s j n/s 0 n)/h n) l (𝓝 (A j)) := by
    induction j with
    | zero => simp [A, div_self (hs 0 _).ne', tendsto_const_nhds]
    | succ j ih =>
      rw [show A (j+1) = A j+(κ-if hd : j < localGapCount R then g ⟨j,hd⟩ else 0) by
        exact Finset.sum_range_succ ..]
      refine ((ih (by omega)).add (hpair j hj)).congr (fun n => ?_)
      simp only [Real.log_div (hs _ _).ne' (hs _ _).ne']
      ring
  have hscale : Tendsto (fun n => ((u n+(R+1) : ℕ) : ℝ)*h n) l (𝓝 1) := by
    simpa only [h,Nat.cast_add,Nat.cast_one,add_assoc] using tendsto_scaled_vertex_weight hz hsc hu R
  have H := tendsto_localSignedSupportingMargin_of_log_edges hx hy R u
    (Eventually.of_forall fun n => sub_pos.mpr (hx (Nat.lt_succ_self (u n))))
    (Eventually.of_forall (hs 0)) hh (Eventually.of_forall fun n => div_pos (hL _) (hz0 _))
    hscale hwidth hprofile
  change Tendsto _ l (𝓝 (unitWidthWindowMargin κ R g)) at H
  have ht := ((tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.comp (offset_top hu (R+1)))).const_add (1 : ℝ)).mul H
  simp only [add_zero,one_mul] at ht
  refine ht.congr (fun n => ?_)
  let i := u n+(R+1)
  have hi : (i : ℝ) ≠ 0 := by exact_mod_cast (show i ≠ 0 by dsimp [i]; omega)
  change (1+(i : ℝ)⁻¹)*localSignedSupportingMargin x y R i = windowSignedMargin x y R i
  unfold localSignedSupportingMargin windowSignedMargin
  field_simp [hi]

theorem ca_window_margin_uniform {a : ℕ → ℕ} {z : ℕ → ℝ} {γ κ K : ℝ} {k : ℕ}
    {f : ℝ → ℝ} (R : ℕ) (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hk : 0 < k) (hf : Regular f)
    (hc : Tendsto (curvature f) atTop (𝓝 κ)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, SimplePrimeRun a (2*(R+1)) i →
      (∀ j, thresholdGapBlock z (localGapCount R) i j ≤ K) →
      |windowSignedMargin (abscissa f a) (caY k a) R (i+(R+1)) -
        unitWidthWindowMargin κ R (thresholdGapBlock z (localGapCount R) i)| ≤ ε := by
  classical
  by_contra h
  rw [eventually_atTop] at h
  push Not at h
  choose u hu hrun hbox herr using h
  have hu' : Tendsto u atTop atTop := tendsto_atTop_mono hu tendsto_id
  let v (i : ℕ) := thresholdGapBlock z (localGapCount R) (u i)
  let S : Set (Fin (localGapCount R) → ℝ) := Set.pi univ (fun _ => Icc 0 K)
  have hS : IsCompact S := by
    convert (isCompact_pi_infinite (fun _ : Fin (localGapCount R) =>
      isCompact_Icc (a := (0 : ℝ)) (b := K))) using 1
    ext g
    simp [S,Pi.le_def,forall_and]
  obtain ⟨g,_,σ,hσ,hlim⟩ := hS.tendsto_subseq (show ∀ i, v i ∈ S from
    fun i j _ => ⟨thresholdGaps_nonneg hz.1 hz.2.1 _,hbox i j⟩)
  have haLim := tendsto_clean_window R ha hz hsc hk hf hc
    (hu'.comp hσ.tendsto_atTop) g (fun i => hrun (σ i)) (fun i => hbox (σ i)) hlim
  have hbLim := (continuous_unitWidthWindowMargin κ R).continuousAt.tendsto.comp hlim
  have hnear := (haLim.sub hbLim).eventually (Metric.ball_mem_nhds _ hε)
  rw [sub_self] at hnear
  obtain ⟨i,hi⟩ := hnear.exists
  exact (herr (σ i)).not_gt (by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, v, Function.comp_apply] using hi)

/-- With the Paper II fixed-block PG premise, signed window margins at
general limiting curvature converge to the integrated-walk margin law. -/
theorem ca_window_margin_weak_of_PG {a : ℕ → ℕ} {z : ℕ → ℝ} {γ κ : ℝ} {k B : ℕ}
    {f : ℝ → ℝ} (R : ℕ) (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hB : ClassicalCAMaxMultiplicityBound B)
    (hpnt : PrimeRankAsymptotic) (hPG : PrimeGapProductHypothesis) (hk : 0 < k)
    (hf : Regular f) (hc : Tendsto (curvature f) atTop (𝓝 κ)) :
    Tendsto (empiricalProbability (windowSignedMargin (abscissa f a) (caY k a) R)) atTop
      (𝓝 ((exponentialGapProduct (localGapCount R)).map (unitWidthWindowMargin κ R))) := by
  classical
  let r := localGapCount R
  let x := thresholdGapBlock z r
  let U := unitWidthWindowMargin κ R
  let F := windowSignedMargin (abscissa f a) (caY k a) R
  have hx := ca_thresholdGapBlock_weak_of_PG ha hz hB hsc hpnt hPG
    (show 0 < r by unfold r localGapCount; omega)
  have hU := continuous_unitWidthWindowMargin κ R
  have hb : Tendsto (empiricalProbability (U ∘ x)) atTop
      (𝓝 ((exponentialGapProduct r).map U)) := by
    simpa only [empiricalProbability_map _ _ hU.measurable] using
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hx hU
  apply (empiricalProbability_tendsto_iff_shift F (R+1)).mpr
  apply empiricalProbability_tendsto_of_prefixMatching _ hb
  intro ε hε
  let η := ε/4
  have hη : 0 < η := by dsimp [η]; positivity
  let K := ((r : ℝ)+1)/η
  have hK : 0 < K := by positivity
  have hsmall : (r : ℝ)/K ≤ η := by
    apply (div_le_iff₀ hK).mpr
    dsimp only [K]
    rw [mul_div_cancel₀ _ hη.ne']
    linarith
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (ca_window_margin_uniform (K := K) R ha hz hsc hk hf hc hε)
  have hshift := tendsto_add_atTop_nat 1
  have hlarge := ((tendsto_natCast_atTop_atTop.comp hshift).const_mul_atTop hη).eventually_ge_atTop (J : ℝ)
  filter_upwards [hshift.eventually (simplePrimeRun_prefix_count ha hz hB hsc (2*(R+1)) η hη),
    hshift.eventually (gap_window_tail_le hz hsc r hK hη),hlarge] with N hgood htail hJ'
  obtain ⟨G,hG,hclean,hGcard⟩ := hgood
  let T := Finset.range (N+1)
  let P (i : ℕ) := ∃ j, K < x i j
  let D := T.filter P
  let H := G \ (D ∪ Finset.range J)
  have hH : H ⊆ T := Finset.sdiff_subset.trans hG
  refine ⟨H,id,hH,by simpa using hH,Set.injOn_id _,?_ ,?_⟩
  · have hd : (D.card : ℝ) ≤ (2*η)*((N+1 : ℕ) : ℝ) := by
      change prefixMean (CAFrequency.indicator P) (N+1) ≤ (r : ℝ)/K+η at htail
      rw [prefixMean_indicator_eq] at htail
      have hN : 0 < ((N+1 : ℕ) : ℝ) := by positivity
      have H := (div_le_iff₀ hN).mp htail
      have hD : prefixCount P (N+1) = D.card := by
        unfold prefixCount D T
        congr 1
        ext i
        simp only [Finset.mem_filter]
      rw [hD] at H
      exact H.trans (mul_le_mul_of_nonneg_right
        (show (r : ℝ)/K+η ≤ 2*η by linarith only [hsmall]) hN.le)
    have hcard : (T \ H).card ≤ (T \ G).card + D.card + J := by
      rw [show T \ H = (T \ G) ∪ (T ∩ (D ∪ Finset.range J)) by
        ext i; simp [H]; tauto]
      have hb := (Finset.card_le_card (Finset.inter_subset_right (s₁ := T) (s₂ := D ∪ Finset.range J))).trans
        (Finset.card_union_le D (Finset.range J))
      rw [Finset.card_range] at hb
      exact (Finset.card_union_le _ _).trans (by omega)
    rw [Finset.card_sdiff_of_subset hH,Finset.card_sdiff_of_subset hG] at hcard
    have H' : ((T.card-H.card : ℕ) : ℝ) ≤ ((T.card-G.card : ℕ) : ℝ) + D.card+J := by exact_mod_cast hcard
    rw [Nat.cast_sub (Finset.card_le_card hH),Nat.cast_sub (Finset.card_le_card hG)] at H'
    change (J : ℝ) ≤ η*((N+1 : ℕ) : ℝ) at hJ'
    simp only [T,Finset.card_range,Nat.cast_succ] at H' hGcard hd hJ'
    dsimp [η] at H' hGcard hd hJ'
    linarith only [H',hGcard,hd,hJ']
  · intro i hi
    obtain ⟨hiG,hiD⟩ := Finset.mem_sdiff.mp hi
    have hiJ : J ≤ i := le_of_not_gt fun h => hiD (Finset.mem_union_right _ (Finset.mem_range.mpr h))
    have hiK : ∀ j, x i j ≤ K := fun j => le_of_not_gt fun h =>
      hiD (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hH hi,⟨j,h⟩⟩))
    simpa only [F,Real.dist_eq,Function.comp_apply,id] using hJ i hiJ (hclean i hiG) hiK

end
end PaperIII
