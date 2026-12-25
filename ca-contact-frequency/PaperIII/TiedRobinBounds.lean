import PaperIII.RobinGapBounds

/-! Passage of the order-one Ramanujan bounds from the unique classical
states at the start of levels to all numerical states at those levels. -/
open CAFrequency FixedLevelFaithful Filter Set
open scoped BigOperators Topology
namespace PaperIII
noncomputable section

def CARamanujanUniqueStateBounds (a : ℕ → ℕ) (γ c C : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ i in atTop, (∃ e, UniqueCAMax e (a i)) →
    c-ε ≤ (Real.exp γ*robinLogTime a i-rho (a i))/Real.exp (-robinLogTime a i/2) ∧
      (Real.exp γ*robinLogTime a i-rho (a i))/Real.exp (-robinLogTime a i/2) ≤ C+ε

theorem exists_left_level_endpoint {a : ℕ → ℕ} {z : ℕ → ℝ} {B : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hB : ClassicalCAMaxMultiplicityBound B) :
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧
      (∀ i, j i ≤ i ∧ i-j i ≤ B ∧ z (j i) = z i) ∧
      ∀ᶠ i in atTop, ∃ e, UniqueCAMax e (a (j i)) := by
  classical
  have hex (i : ℕ) : ∃ j, z j = z i := ⟨i,rfl⟩
  let j (i : ℕ) := Nat.find (hex i)
  have he (i : ℕ) : z (j i) = z i := Nat.find_spec (hex i)
  have hj (i : ℕ) : j i ≤ i := Nat.find_min' (hex i) rfl
  have hcard (i : ℕ) : i-j i ≤ B := by
    let F := (Finset.Icc (j i) i).image a
    have H := hB _ (hz.2.2 i).1.2.1 F (by
      intro n hn
      obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨hm₁,hm₂⟩ := Finset.mem_Icc.mp hm
      have hh : z m = z i := (hz.1 hm₂).antisymm ((he i).symm.le.trans (hz.1 hm₁))
      rw [← hh]
      exact (hz.2.2 m).1)
    change ((Finset.Icc (j i) i).image a).card ≤ B at H
    rw [Finset.card_image_of_injective _ ha.strictMono.injective,Nat.card_Icc] at H
    omega
  have htop : Tendsto j atTop atTop := by
    refine tendsto_atTop.mpr fun N => ?_
    filter_upwards [eventually_ge_atTop (N+B)] with i hi
    have := hcard i
    omega
  refine ⟨j,htop,fun i => ⟨hj i,hcard i,he i⟩,?_⟩
  filter_upwards [htop.eventually_ge_atTop 1] with i hi
  have hpred : j i-1+1 = j i := by omega
  rw [← hpred]
  apply unique_at_strict_threshold_increase hz (i := j i-1)
  rw [hpred]
  refine (hz.1 (Nat.sub_le ..)).lt_of_ne (fun h => ?_)
  exact Nat.find_min (hex i) (show j i-1 < j i by omega) (h.trans (he i))

private theorem firstCritical_mul_log_le_inv {x : ℝ} (hx : 1 < x) :
    firstCritical x*Real.log x ≤ 1/x := by
  unfold firstCritical
  rw [div_mul_cancel₀ _ (Real.log_pos hx).ne']
  have h := Real.log_le_sub_one_of_pos (show 0 < 1+1/x by positivity)
  linarith only [h]

private theorem time_log_ratio_tendsto_one {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) :
    Tendsto (fun i => robinLogTime a i/Real.log (z i)) atTop (𝓝 1) := by
  have H := (Real.continuousAt_log one_ne_zero).tendsto.comp
    (tendsto_log_ca_state_div_threshold ha hz.2.1 hsc)
  rw [Real.log_one] at H
  have Q := (H.div_atTop (tendsto_logThreshold_atTop hsc)).const_add 1
  rw [add_zero] at Q
  refine Q.congr fun i => ?_
  have hti := start_pos.trans_le (time_ge ha i)
  have hzi := zero_lt_one.trans (hz.2.1 i)
  change 1+Real.log (time a i/z i)/Real.log (z i) = _
  rw [Real.log_div hti.ne' hzi.ne']
  change _ = Real.log (time a i)/Real.log (z i)
  field_simp [(Real.log_pos (hz.2.1 i)).ne']
  ring

/-- At tied numerical states the order-one Ramanujan normalization has a
vanishing difference from its value at the start of the same level. -/
theorem ca_tied_scaled_deficit_difference_zero {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ} {B : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    (hJ : ∀ i, j i ≤ i ∧ i-j i ≤ B ∧ z (j i) = z i) :
    Tendsto (fun i => ((Real.exp γ*robinLogTime a i-rho (a i))-
      (Real.exp γ*robinLogTime a (j i)-rho (a (j i))))*Real.sqrt (time a i)) atTop (𝓝 0) := by
  let E := Real.exp γ
  let D (i : ℕ) := E*robinLogTime a i-rho (a i)
  have hE : 0 < E := Real.exp_pos _
  have hx (i : ℕ) : 0 < z i := zero_lt_one.trans (hz.2.1 i)
  have ht (i : ℕ) : 0 < time a i := start_pos.trans_le (time_ge ha i)
  have hρ (i : ℕ) : 0 < rho (a i) := rho_pos (hz.2.2 i).1.1
  have hab (i : ℕ) : 0 ≤ time a i-time a (j i) ∧ time a i-time a (j i) ≤ (B : ℝ)*Real.log (z i) := by
    have hw := (sum_Ico_slope_differences (time a) (hJ i).1).symm
    rw [hw]
    refine ⟨Finset.sum_nonneg fun m _ => sub_nonneg.mpr ((time_strict ha).monotone (Nat.le_succ m)),?_⟩
    calc
      _ ≤ ∑ _m ∈ Finset.Ico (j i) i, Real.log (z i) := Finset.sum_le_sum fun m hm =>
        (ca_log_width_le_log_threshold ha hz m).trans
          (Real.log_le_log (hx m) (hz.1 (Finset.mem_Ico.mp hm).2.le))
      _ ≤ _ := by
        rw [Finset.sum_const,Nat.card_Ico,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr (hJ i).2.1) (Real.log_pos (hz.2.1 i)).le
  have hlog (i : ℕ) : Real.log (rho (a i))-Real.log (rho (a (j i))) =
      firstCritical (z i)*(time a i-time a (j i)) := by
    have h₁ := (hz.2.2 i).1
    have h₂ := (hz.2.2 (j i)).1
    rw [(hJ i).2.2] at h₂
    have hl := global_log_optimality h₁ h₂.1
    have hr := global_log_optimality h₂ h₁.1
    change Real.log (rho (a (j i)))-firstCritical (z i)*time a (j i) ≤
      Real.log (rho (a i))-firstCritical (z i)*time a i at hl
    change Real.log (rho (a i))-firstCritical (z i)*time a i ≤
      Real.log (rho (a (j i)))-firstCritical (z i)*time a (j i) at hr
    linarith only [hl,hr,show firstCritical (z i)*(time a i-time a (j i)) =
      firstCritical (z i)*time a i-firstCritical (z i)*time a (j i) by ring]
  have horig (i : ℕ) : 0 ≤ rho (a i)-rho (a (j i)) ∧
      rho (a i)-rho (a (j i)) ≤ rho (a i)*((B : ℝ)/z i) := by
    have hϕ := firstCritical_pos (hz.2.1 i)
    let L := Real.log (rho (a i))-Real.log (rho (a (j i)))
    have hL : 0 ≤ L := by rw [show L = _ from hlog i]; exact mul_nonneg hϕ.le (hab i).1
    have hL' : L ≤ (B : ℝ)/z i := by
      rw [show L = _ from hlog i]
      calc
        _ ≤ firstCritical (z i)*((B : ℝ)*Real.log (z i)) := mul_le_mul_of_nonneg_left (hab i).2 hϕ.le
        _ ≤ _ := by
          have H := mul_le_mul_of_nonneg_left (firstCritical_mul_log_le_inv (hz.2.1 i)) (Nat.cast_nonneg (α := ℝ) B)
          linarith only [H,show (B : ℝ)*(1/z i) = B/z i by ring,
            show (B : ℝ)*(firstCritical (z i)*Real.log (z i)) =
              firstCritical (z i)*((B : ℝ)*Real.log (z i)) by ring]
    have he : rho (a (j i)) = rho (a i)*Real.exp (-L) := by
      unfold L
      rw [neg_sub,Real.exp_sub,Real.exp_log (hρ _),Real.exp_log (hρ _)]
      field_simp [(hρ i).ne']
    refine ⟨sub_nonneg.mpr (he.trans_le ?_),?_⟩
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hL)) (hρ i).le
    · rw [he,← mul_one_sub]
      exact mul_le_mul_of_nonneg_left
        (show 1-Real.exp (-L) ≤ (B : ℝ)/z i by linarith only [Real.add_one_le_exp (-L),hL']) (hρ i).le
  have hu (i : ℕ) : 0 ≤ robinLogTime a i-robinLogTime a (j i) ∧
      robinLogTime a i-robinLogTime a (j i) ≤ (B : ℝ)*Real.log (z i)/time a (j i) := by
    have H := Real.log_le_sub_one_of_pos (div_pos (ht i) (ht (j i)))
    rw [Real.log_div (ht i).ne' (ht (j i)).ne',← div_self (ht (j i)).ne',← sub_div] at H
    exact ⟨sub_nonneg.mpr ((robinLogTime_strictMono ha).monotone (hJ i).1),
      H.trans (div_le_div_of_nonneg_right (hab i).2 (ht _).le)⟩
  have htime := tendsto_log_ca_state_div_threshold ha hz.2.1 hsc
  have htime' : Tendsto (fun i => time a (j i)/z i) atTop (𝓝 1) := by
    apply (htime.comp hj).congr
    intro i
    rw [← (hJ i).2.2]
    rfl
  have hρT : Tendsto (fun i => rho (a i)/Real.log (z i)) atTop (𝓝 E) := by
    have H := (ca_robin_ratio_tendsto ha hsc).mul (time_log_ratio_tendsto_one ha hz hsc)
    rw [mul_one] at H
    refine H.congr fun i => ?_
    change (rho (a i)/robinLogTime a i)*(robinLogTime a i/Real.log (z i)) = _
    field_simp [(robinLogTime_pos ha i).ne',(Real.log_pos (hz.2.1 i)).ne']
  have hlogSmall : Tendsto (fun i => Real.log (z i)/Real.sqrt (z i)) atTop (𝓝 0) :=
    (by simpa only [← Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).tendsto_div_nhds_zero :
      Tendsto (fun x : ℝ => Real.log x/Real.sqrt x) atTop (𝓝 0)).comp (tendsto_threshold_atTop hz hsc)
  have H := (hlogSmall.const_mul (2*(3*E+1)*(B : ℝ)))
  rw [mul_zero] at H
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine tendsto_const_nhds.squeeze' H (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [htime.eventually (Iio_mem_nhds (show (1 : ℝ) < 2 by norm_num)),
    htime'.eventually (Ioi_mem_nhds (show (1/2 : ℝ) < 1 by norm_num)),
    hρT.eventually (Iio_mem_nhds (show E < E+1 by linarith))] with i hti htj hri
  let Z := z i
  have hsqrt : Real.sqrt (time a i) ≤ 2*Real.sqrt Z := by
    have Ht : time a i ≤ 4*Z := by
      have H' := (div_lt_iff₀ (hx i)).mp hti
      change time a i < 2*Z at H'
      linarith only [H',hx i]
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by norm_num at Ht ⊢; exact Ht)
  have htj' : Z/2 < time a (j i) := by
    have := (lt_div_iff₀ (hx i)).mp htj
    change (1/2 : ℝ)*Z < time a (j i) at this
    linarith only [this]
  have hρi : rho (a i) ≤ (E+1)*Real.log Z :=
    ((div_lt_iff₀ (Real.log_pos (hz.2.1 i))).mp hri).le
  have hZ : 0 < Z := hx i
  have hL : 0 < Real.log Z := Real.log_pos (hz.2.1 i)
  have hUbound : robinLogTime a i-robinLogTime a (j i) ≤ 2*B*Real.log Z/Z := by
    refine (hu i).2.trans ((div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) hL.le)
      (by positivity : 0 < Z/2) htj'.le).trans_eq ?_)
    ring
  have hRbound : rho (a i)-rho (a (j i)) ≤ (E+1)*B*Real.log Z/Z := by
    refine (horig i).2.trans ((mul_le_mul_of_nonneg_right hρi
      (div_nonneg (Nat.cast_nonneg _) hZ.le)).trans_eq ?_)
    ring
  have hD : |D i-D (j i)| ≤ (3*E+1)*B*Real.log Z/Z := by
    rw [show D i-D (j i) = E*(robinLogTime a i-robinLogTime a (j i))-
      (rho (a i)-rho (a (j i))) by unfold D; ring]
    refine ((abs_sub_le _ 0 _).trans ?_)
    simp only [sub_zero,zero_sub,abs_neg]
    rw [abs_of_nonneg (mul_nonneg hE.le (hu i).1),abs_of_nonneg (horig i).1]
    exact (add_le_add (mul_le_mul_of_nonneg_left hUbound hE.le) hRbound).trans_eq (by ring)
  change |(D i-D (j i))*Real.sqrt (time a i)| ≤ (2*(3*E+1)*(B : ℝ))*(Real.log Z/Real.sqrt Z)
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  have hZR : Real.sqrt Z/Z = 1/Real.sqrt Z := by
    apply (div_eq_div_iff hZ.ne' (Real.sqrt_pos.mpr hZ).ne').mpr
    rw [← pow_two,Real.sq_sqrt hZ.le,one_mul]
  refine (mul_le_mul hD hsqrt (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_
  calc
    _ = (2*(3*E+1)*(B : ℝ))*(Real.log Z*(Real.sqrt Z/Z)) := by ring
    _ = _ := by rw [hZR, mul_one_div]


theorem ca_ramanujan_bounds_through_ties {a : ℕ → ℕ} {z : ℕ → ℝ} {γ c C : ℝ} {B : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hB : ClassicalCAMaxMultiplicityBound B)
    (hRam : CARamanujanUniqueStateBounds a γ c C) :
    CARamanujanAsymptoticBounds a γ c C := by
  obtain ⟨j,hj,hJ,huniq⟩ := exists_left_level_endpoint ha hz hB
  let D (i : ℕ) := Real.exp γ*robinLogTime a i-rho (a i)
  let A (i : ℕ) := D i*Real.sqrt (time a i)
  have ht (i : ℕ) : 0 < time a i := start_pos.trans_le (time_ge ha i)
  have hA (i : ℕ) : (Real.exp γ*robinLogTime a i-rho (a i))/Real.exp (-robinLogTime a i/2) = A i := by
    change D i/Real.exp (-robinLogTime a i/2) = D i*Real.sqrt (time a i)
    rw [show -robinLogTime a i/2 = -(robinLogTime a i/2) by ring,Real.exp_neg,div_inv_eq_mul]
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos (ht i)]
    unfold robinLogTime
    ring_nf
  have haBound (ε : ℝ) (hε : 0 < ε) : ∀ᶠ i in atTop, c-ε ≤ A (j i) ∧ A (j i) ≤ C+ε := by
    filter_upwards [hj.eventually (hRam ε hε),huniq] with i hi hu
    have H := hi hu
    rwa [hA] at H
  have H := tendsto_log_ca_state_div_threshold ha hz.2.1 hsc
  have H' : Tendsto (fun i => time a (j i)/z i) atTop (𝓝 1) := by
    refine (H.comp hj).congr (fun i => ?_)
    change time a (j i)/z (j i) = _
    rw [(hJ i).2.2]
  have hratio : Tendsto (fun i => Real.sqrt (time a i)/Real.sqrt (time a (j i))) atTop (𝓝 1) := by
    have HH := (H.div H' one_ne_zero).sqrt
    simp only [div_one,Real.sqrt_one] at HH
    refine HH.congr fun i => ?_
    change Real.sqrt ((time a i/z i)/(time a (j i)/z i)) = _
    have he : (time a i/z i)/(time a (j i)/z i) = time a i/time a (j i) := by
      field_simp [(zero_lt_one.trans (hz.2.1 i)).ne',(ht (j i)).ne']
    rw [he,Real.sqrt_div (ht i).le]
  have hmul : Tendsto (fun i => A (j i)*(Real.sqrt (time a i)/Real.sqrt (time a (j i))-1))
      atTop (𝓝 0) := by
    let B₀ := |c-1|+|C+1|
    have H := ((hratio.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs.const_mul B₀)
    rw [sub_self,abs_zero,mul_zero] at H
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine tendsto_const_nhds.squeeze' H (Eventually.of_forall fun _ => abs_nonneg _) ?_
    filter_upwards [haBound 1 zero_lt_one] with i hi
    simp only [Function.comp_apply,abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact abs_le.mpr ⟨by linarith only [hi.1,neg_abs_le (c-1),abs_nonneg (C+1)],
      by linarith only [hi.2,le_abs_self (C+1),abs_nonneg (c-1)]⟩
  have herr : Tendsto (fun i => A i-A (j i)) atTop (𝓝 0) := by
    have H := (ca_tied_scaled_deficit_difference_zero ha hz hsc hj hJ).add hmul
    rw [add_zero] at H
    refine H.congr fun i => ?_
    change (D i-D (j i))*Real.sqrt (time a i)+A (j i)*
      (Real.sqrt (time a i)/Real.sqrt (time a (j i))-1) = _
    unfold A
    field_simp [(Real.sqrt_pos.mpr (ht (j i))).ne']
    ring
  intro ε hε
  filter_upwards [haBound (ε/2) (half_pos hε),
    herr.eventually (Metric.ball_mem_nhds _ (half_pos hε))] with i hi hi'
  rw [hA]
  simp only [Real.dist_eq,sub_zero,abs_lt] at hi'
  exact ⟨by linarith only [hi.1,hi'.1],by linarith only [hi.2,hi'.2]⟩


def AdjacentMaximumPreserving (x y : ℕ → ℝ) (l r : ℕ) : Prop :=
  l < r ∧ maxPreservingContact x y l ∧ maxPreservingContact x y r ∧
    ∀ i, l < i → i < r → ¬ maxPreservingContact x y i

theorem ca_max_preserving_gap_ramanujan {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ} {k B : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hB : ClassicalCAMaxMultiplicityBound B) (hk : 0 < k)
    (hRobin : StrictRobinOnTail a γ)
    (hc : 0 < ramanujanLowerConstant γ) (hC : ramanujanLowerConstant γ ≤ ramanujanUpperConstant γ)
    (hRam : CARamanujanUniqueStateBounds a γ (ramanujanLowerConstant γ) (ramanujanUpperConstant γ)) :
    ∀ ε > (0 : ℝ), ∀ᶠ l in atTop, ∀ r,
      AdjacentMaximumPreserving (abscissa (robinPower k) a) (caY k a) l r →
        robinLogTime a r-robinLogTime a l ≤
          4*Real.arcosh (ramanujanUpperConstant γ/ramanujanLowerConstant γ)+ε := by
  let x := abscissa (robinPower k) a
  let y := caY k a
  have H := ca_ramanujan_bounds_through_ties ha hz hsc hB hRam
  have hco := H.to_coarse hc
  have hconst : ramanujanLowerConstant γ/2 ≤ ramanujanUpperConstant γ+ramanujanLowerConstant γ/2 :=
    by linarith only [hc,hC]
  have hdef := robinDeficit_tendsto_zero_of_ramanujan ha hsc hk (half_pos hc) hconst hco
  intro ε hε
  refine (ca_robin_adjacent_gap_sharp ha hz hsc hk hc hC H ε hε).mono fun l hl r h => ?_
  have h' : AdjacentContacts x y l r := by
    refine ⟨h.1,(maxPreservingContact_contact h.2.1).2,(maxPreservingContact_contact h.2.2.1).2,?_⟩
    intro i hi hir hi'
    exact h.2.2.2 i hi hir ((ca_robin_hulls_eq ha hk hRobin hdef).mpr ⟨Nat.zero_lt_of_lt hi,hi'⟩)
  exact hl r h'

def maxPreservingCount (x y : ℕ → ℝ) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range N).filter (maxPreservingContact x y)).card

theorem ca_max_preserving_count_log_lower {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ} {k B : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hB : ClassicalCAMaxMultiplicityBound B) (hk : 0 < k)
    (hRobin : StrictRobinOnTail a γ)
    (hc : 0 < ramanujanLowerConstant γ) (hC : ramanujanLowerConstant γ ≤ ramanujanUpperConstant γ)
    (hRam : CARamanujanUniqueStateBounds a γ (ramanujanLowerConstant γ) (ramanujanUpperConstant γ)) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ N : ℕ in atTop,
      b*Real.log (N : ℝ) ≤
        (maxPreservingCount (abscissa (robinPower k) a) (caY k a) N : ℝ) := by
  have H := (ca_ramanujan_bounds_through_ties ha hz hsc hB hRam).to_coarse hc
  have h₁ := half_pos hc
  have h₂ : ramanujanLowerConstant γ/2 ≤ ramanujanUpperConstant γ+ramanujanLowerConstant γ/2 :=
    by linarith only [hc,hC]
  have hdef := robinDeficit_tendsto_zero_of_ramanujan ha hsc hk h₁ h₂ H
  obtain ⟨b,hb,h⟩ := ca_robin_contact_count_log_lower ha hz hsc hk h₁ h₂ H hRobin
  refine ⟨b,hb,h.mono fun N hN => ?_⟩
  have he : maxPreservingCount (abscissa (robinPower k) a) (caY k a) N =
      fullContactCount (abscissa (robinPower k) a) (caY k a) N := by
    unfold maxPreservingCount fullContactCount
    congr 1
    ext i
    simp only [Finset.mem_filter,ca_robin_hulls_eq ha hk hRobin hdef]
  rwa [he]

end
end PaperIII
