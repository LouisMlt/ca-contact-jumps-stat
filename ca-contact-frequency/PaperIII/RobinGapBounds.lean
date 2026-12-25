import PaperIII.RobinDeficitScales
import PaperIII.FaceCounts

/-! Quantitative support estimates for the maximum-preserving coordinate.
The two-sided Ramanujan estimate enters only on the classical ordinates. -/
open CAFrequency FixedLevelFaithful Filter Set
open scoped BigOperators Topology
namespace PaperIII
noncomputable section

def robinDeficitScale (k : ℕ) (u : ℝ) : ℝ := u^(k-1)*Real.exp (-u/2)

def CARamanujanOrderOneBounds (a : ℕ → ℕ) (γ c C : ℝ) : Prop :=
  ∀ᶠ i in atTop,
    c*Real.exp (-robinLogTime a i/2) ≤ Real.exp γ*robinLogTime a i-rho (a i) ∧
      Real.exp γ*robinLogTime a i-rho (a i) ≤ C*Real.exp (-robinLogTime a i/2)

theorem robinDeficit_bounds_of_order_one {a : ℕ → ℕ} {z : ℕ → ℝ} {γ c C : ℝ} {k : ℕ}
    (ha : CATailEnumeration a) (hsc : CAThresholdScales a z γ) (hk : 0 < k)
    (hc : 0 < c) (hC : c ≤ C) (h : CARamanujanOrderOneBounds a γ c C) :
    ∃ c' C' : ℝ, 0 < c' ∧ c' ≤ C' ∧ ∀ᶠ i in atTop,
      c'*robinDeficitScale k (robinLogTime a i) ≤ robinDeficit k γ a i ∧
        robinDeficit k γ a i ≤ C'*robinDeficitScale k (robinLogTime a i) := by
  let K := (k : ℝ)*(Real.exp γ)^(k-1)
  have hK : 0 < K := mul_pos (Nat.cast_pos.mpr hk) (pow_pos (Real.exp_pos _) _)
  have hC0 := hc.trans_le hC
  have hK' : c*K/2 ≤ 2*C*K := by
    linarith only [mul_le_mul_of_nonneg_right hC hK.le,mul_pos hc hK]
  refine ⟨c*K/2,2*C*K,by positivity,hK',?_⟩
  have HC := (ramanujanOrderCoefficient_tendsto_one ha hsc hk).eventually
    (Ioo_mem_nhds (show (1/2 : ℝ) < 1 by norm_num) (show (1 : ℝ) < 2 by norm_num))
  filter_upwards [h,HC] with i hi hi'
  let u := robinLogTime a i
  let Δ := Real.exp γ*u-rho (a i)
  let F := K*u^(k-1)
  have hF : 0 ≤ F := mul_nonneg hK.le (pow_nonneg (robinLogTime_pos ha i).le _)
  have hΔ : 0 ≤ Δ := (mul_pos hc (Real.exp_pos _)).le.trans hi.1
  have hP : 0 ≤ ramanujanOrderCoefficient a γ k i := (by norm_num : (0 : ℝ) ≤ 1/2).trans hi'.1.le
  have H := robinDeficit_eq_order_one_mul ha γ hk i
  change robinDeficit k γ a i = Δ*F*ramanujanOrderCoefficient a γ k i at H
  rw [H]
  constructor
  · have H' := mul_le_mul (mul_le_mul_of_nonneg_right hi.1 hF) hi'.1.le
      (by positivity : 0 ≤ (1/2 : ℝ)) (mul_nonneg hΔ hF)
    convert H' using 1
    unfold F robinDeficitScale
    ring
  · have H' := mul_le_mul (mul_le_mul_of_nonneg_right hi.2 hF) hi'.2.le hP
      (by positivity : 0 ≤ C*Real.exp (-u/2)*F)
    convert H' using 1
    unfold F robinDeficitScale
    ring

private theorem fixed_shift_ratio {ι : Type*} {l : Filter ι} {u v : ι → ℝ} {h : ℝ}
    (hu : Tendsto u l atTop) (hv : Tendsto (fun i => v i-u i) l (𝓝 h)) :
    Tendsto (fun i => v i/u i) l (𝓝 1) := by
  have H := (hv.div_atTop hu).const_add (1 : ℝ)
  rw [add_zero] at H
  refine H.congr' ?_
  filter_upwards [hu.eventually_gt_atTop 0] with i hi
  change 1+(v i-u i)/u i = _
  field_simp [hi.ne']
  ring

private theorem fixed_shift_pow_difference {ι : Type*} {l : Filter ι} {u v : ι → ℝ} {h : ℝ}
    (k : ℕ) (hu : Tendsto u l atTop) (hv : Tendsto (fun i => v i-u i) l (𝓝 h)) :
    Tendsto (fun i => ((v i)^k-(u i)^k)/(u i)^(k-1)) l (𝓝 (k*h)) := by
  have H := fixed_shift_ratio hu hv
  have H' := (tendsto_finsetSum (Finset.range k) (fun j _ => H.pow j)).mul hv
  simp only [one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at H'
  refine H'.congr' ?_
  filter_upwards [hu.eventually_gt_atTop 0] with i hi
  change (∑ j ∈ Finset.range k, (v i/u i)^j)*(v i-u i) = _
  have hg (j : ℕ) (hj : j ∈ Finset.range k) :
      (v i/u i)^j*(u i)^(k-1) = (v i)^j*(u i)^(k-1-j) := by
    have Hk : k-1-j+j = k-1 := by have := Finset.mem_range.mp hj; omega
    calc
      _ = ((v i)^j/(u i)^j)*((u i)^(k-1-j)*(u i)^j) := by rw [← pow_add,Hk,div_pow]
      _ = _ := by field_simp [(pow_pos hi j).ne']
  have he := geom_sum₂_mul (v i) (u i) k
  apply (eq_div_iff (pow_pos hi _).ne').mpr
  rw [mul_comm _ ((u i)^(k-1)),← mul_assoc,mul_comm ((u i)^(k-1)),Finset.sum_mul]
  simpa only [Finset.sum_congr rfl hg] using he

private theorem fixed_shift_deficit_scale {ι : Type*} {l : Filter ι} {u v : ι → ℝ} {h : ℝ}
    (k : ℕ) (hu : Tendsto u l atTop) (hv : Tendsto (fun i => v i-u i) l (𝓝 h)) :
    Tendsto (fun i => robinDeficitScale k (v i)/robinDeficitScale k (u i))
      l (𝓝 (Real.exp (-h/2))) := by
  have H := (fixed_shift_ratio hu hv).pow (k-1)
  have J := Real.continuous_exp.continuousAt.tendsto.comp (hv.neg.div_const 2)
  have K := H.mul J
  rw [one_pow,one_mul] at K
  refine K.congr fun i => ?_
  change (v i/u i)^(k-1)*Real.exp (-(v i-u i)/2) = _
  rw [robinDeficitScale,robinDeficitScale,mul_div_mul_comm,div_pow,
    ← Real.exp_sub,show -v i/2-(-u i/2) = -(v i-u i)/2 by ring]

/-- Every support at a late CA contact has the same exponential order
above the limiting Robin slope. -/
theorem ca_robin_support_excess_bounds {a : ℕ → ℕ} {z : ℕ → ℝ} {γ c C : ℝ} {k : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hk : 0 < k) (hc : 0 < c) (hC : c ≤ C)
    (hRam : CARamanujanOrderOneBounds a γ c C) :
    ∃ c' C' : ℝ, 0 < c' ∧ 0 < C' ∧ ∀ᶠ i in atTop, ∀ s,
      Supports (abscissa (robinPower k) a) (caY k a) i s →
        c'*Real.exp (-robinLogTime a i/2) ≤ s-(Real.exp γ)^k ∧
          s-(Real.exp γ)^k ≤ C'*Real.exp (-robinLogTime a i/2) := by
  obtain ⟨b,B,hb,hB,hdef⟩ := robinDeficit_bounds_of_order_one ha hsc hk hc hC hRam
  have hB0 := hb.trans_le hB
  let u := robinLogTime a
  let W := robinDeficitScale k
  let d := robinDeficit k γ a
  let X := abscissa (robinPower k) a
  let K := (k : ℝ)
  have hK : 0 < K := Nat.cast_pos.mpr hk
  let h := 2*Real.log (2*B/b)+2
  have hR : 1 < 2*B/b := (lt_div_iff₀ hb).mpr (by linarith only [hb,hB])
  have hh : 0 < h := by have := Real.log_pos hR; dsimp [h]; linarith
  have hsmall : Real.exp (-h/2) < b/(2*B) := by
    calc
      _ < Real.exp (-Real.log (2*B/b)) := Real.exp_lt_exp.mpr (by dsimp [h]; linarith)
      _ = _ := by rw [Real.exp_neg,Real.exp_log (zero_lt_one.trans hR),inv_div]
  obtain ⟨j,hj,hsample⟩ := ca_robin_mesh_sampling ha hz hsc
  have htop : Tendsto u atTop atTop := robinLogTime_tendsto_atTop ha
  let v (i : ℕ) := j (u i+h)
  let w (i : ℕ) := j (u i-h)
  have haV : Tendsto (fun i => u i+h) atTop atTop := tendsto_atTop_add_const_right _ _ htop
  have haW : Tendsto (fun i => u i-h) atTop atTop := tendsto_atTop_add_const_right _ (-h) htop
  have hV : Tendsto (fun i => u (v i)-u i) atTop (𝓝 h) := by
    have H := (hsample.comp haV).const_add h
    rw [add_zero] at H
    exact H.congr (fun i => by dsimp [v,u,Function.comp_def]; ring)
  have hW : Tendsto (fun i => u (w i)-u i) atTop (𝓝 (-h)) := by
    have H := (hsample.comp haW).const_add (-h)
    rw [add_zero] at H
    exact H.congr (fun i => by dsimp [w,u,Function.comp_def]; ring)
  have hu (i : ℕ) : 0 < u i := robinLogTime_pos ha i
  have Wpos (i : ℕ) : 0 < W (u i) := mul_pos (pow_pos (hu i) _) (Real.exp_pos _)
  let L := Real.exp (h/2)
  have hL : 0 < L := Real.exp_pos _
  have hpowV := fixed_shift_pow_difference k htop hV
  have hpowW := fixed_shift_pow_difference k htop hW
  have hscaleV := fixed_shift_deficit_scale k htop hV
  have hscaleW := fixed_shift_deficit_scale k htop hW
  have hkh : 0 < K*h := mul_pos hK hh
  have hpowV' := hpowV.eventually (Iio_mem_nhds (show K*h < 2*(K*h) by linarith))
  have hpowW' := hpowW.eventually (Iio_mem_nhds (show (k : ℝ)*(-h) < -(K*h)/2 by
    change K*(-h) < -(K*h)/2
    linarith only [hkh,show K*(-h) = -(K*h) by ring]))
  have hscaleW' := hscaleW.eventually (Iio_mem_nhds (show Real.exp (-(-h)/2) < 2*L by
    rw [neg_neg]; linarith only [hL]))
  refine ⟨b/(4*(K*h)),4*B*L/(K*h),by positivity,by positivity,?_⟩
  filter_upwards [hdef,(hj.comp haV).eventually hdef,(hj.comp haW).eventually hdef,
    hV.eventually (Ioi_mem_nhds hh),hW.eventually (Iio_mem_nhds (neg_neg_of_pos hh)),
    hpowV',hpowW',hscaleV.eventually (Iio_mem_nhds hsmall),hscaleW']
    with i hi hiV hiW hvi hwi hXV hXW hDV hDW
  intro s hs
  have hiv : i < v i := (robinLogTime_strictMono ha).lt_iff_lt.mp (sub_pos.mp hvi)
  have hwi' : w i < i := (robinLogTime_strictMono ha).lt_iff_lt.mp (sub_neg.mp hwi)
  have hx := abscissa_strict ha (robinPower_regular hk)
  have hXV0 : 0 < X (v i)-X i := sub_pos.mpr (hx hiv)
  have hXW0 : 0 < X i-X (w i) := sub_pos.mpr (hx hwi')
  change b*W (u i) ≤ d i ∧ d i ≤ B*W (u i) at hi
  change b*W (u (v i)) ≤ d (v i) ∧ d (v i) ≤ B*W (u (v i)) at hiV
  change b*W (u (w i)) ≤ d (w i) ∧ d (w i) ≤ B*W (u (w i)) at hiW
  have hp : 0 < (u i)^(k-1) := pow_pos (hu i) _
  have hXV₁ : X (v i)-X i ≤ (2*(K*h))*(u i)^(k-1) :=
    ((div_lt_iff₀ hp).mp hXV).le
  have hXW₁ : ((K*h)/2)*(u i)^(k-1) ≤ X i-X (w i) := by
    have H := (div_lt_iff₀ hp).mp hXW
    change X (w i)-X i < -(K*h)/2*(u i)^(k-1) at H
    linarith only [H,show (-(K*h)/2)*(u i)^(k-1) = -(((K*h)/2)*(u i)^(k-1)) by ring]
  have hDV₁ : W (u (v i)) ≤ (b/(2*B))*W (u i) := ((div_lt_iff₀ (Wpos i)).mp hDV).le
  have hDW₁ : W (u (w i)) ≤ (2*L)*W (u i) := ((div_lt_iff₀ (Wpos i)).mp hDW).le
  have hDV₂ : (b/2)*W (u i) ≤ d i-d (v i) := by
    have H := mul_le_mul_of_nonneg_left hDV₁ hB0.le
    have he : B*(b/(2*B)*W (u i)) = (b/2)*W (u i) := by field_simp [hB0.ne']
    rw [he] at H
    exact show (b/2)*W (u i) ≤ d i-d (v i) by linarith only [H,hi.1,hiV.2]
  have hDW₂ : d (w i)-d i ≤ (2*B*L)*W (u i) := by
    have H := mul_le_mul_of_nonneg_left hDW₁ hB0.le
    have hi0 : 0 ≤ d i := (mul_pos hb (Wpos i)).le.trans hi.1
    exact show d (w i)-d i ≤ (2*B*L)*W (u i) by
      linarith only [H,hi0,hiW.2,show B*(2*L*W (u i)) = 2*B*L*W (u i) by ring]
  have H := robin_support_deficit_slope_bounds ha hk γ hwi' hiv hs
  change (d i-d (v i))/(X (v i)-X i) ≤ _ ∧ _ ≤ (d (w i)-d i)/(X i-X (w i)) at H
  constructor
  · refine le_trans ?_ H.1
    calc
      _ = ((b/2)*W (u i))/((2*(K*h))*(u i)^(k-1)) := by
        unfold W robinDeficitScale
        field_simp [hp.ne',hkh.ne']
        ring
      _ ≤ ((b/2)*W (u i))/(X (v i)-X i) :=
        div_le_div_of_nonneg_left (mul_nonneg (by positivity) (Wpos i).le) hXV0 hXV₁
      _ ≤ _ := div_le_div_of_nonneg_right hDV₂ hXV0.le
  · refine H.2.trans ?_
    calc
      _ ≤ ((2*B*L)*W (u i))/(X i-X (w i)) := div_le_div_of_nonneg_right hDW₂ hXW0.le
      _ ≤ ((2*B*L)*W (u i))/(((K*h)/2)*(u i)^(k-1)) :=
        div_le_div_of_nonneg_left (mul_nonneg (by positivity) (Wpos i).le)
          (mul_pos (half_pos hkh) hp) hXW₁
      _ = _ := by
        unfold W robinDeficitScale
        field_simp [hp.ne',hkh.ne']
        ring


theorem ca_robin_adjacent_gap_bounded {a : ℕ → ℕ} {z : ℕ → ℝ} {γ c C : ℝ} {k : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hk : 0 < k) (hc : 0 < c) (hC : c ≤ C)
    (hRam : CARamanujanOrderOneBounds a γ c C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ l in atTop, ∀ v,
      AdjacentContacts (abscissa (robinPower k) a) (caY k a) l v →
        robinLogTime a v-robinLogTime a l ≤ B := by
  obtain ⟨b,B,hb,hB,H⟩ := ca_robin_support_excess_bounds ha hz hsc hk hc hC hRam
  obtain ⟨J,hJ⟩ := eventually_atTop.mp H
  refine ⟨max 0 (2*(Real.log B-Real.log b)),le_max_left ..,?_⟩
  filter_upwards [eventually_ge_atTop J] with l hl
  intro v hv
  have hx := abscissa_strict ha (robinPower_regular hk)
  have hl' := adjacent_chord_supports hx hv
  have hv' := chord_supports_at_right hx hv.1 hl'
  have H := (hJ l hl _ hl').1.trans (hJ v (hl.trans hv.1.le) _ hv').2
  have Hlog := Real.log_le_log (mul_pos hb (Real.exp_pos _)) H
  rw [Real.log_mul hb.ne' (Real.exp_ne_zero _),Real.log_mul hB.ne' (Real.exp_ne_zero _),
    Real.log_exp,Real.log_exp] at Hlog
  exact (show robinLogTime a v-robinLogTime a l ≤ 2*(Real.log B-Real.log b) by
    linarith only [Hlog]).trans (le_max_right ..)

theorem ca_robin_fitted_excess_bounds {a : ℕ → ℕ} {z : ℕ → ℝ} {γ c C : ℝ} {k : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hk : 0 < k) (hc : 0 < c) (hC : c ≤ C)
    (hRam : CARamanujanOrderOneBounds a γ c C) {v : ℕ → ℕ} (hv : StrictMono v) (hv0 : v 0 = 0)
    (hf : ∀ j, AdjacentContacts (abscissa (robinPower k) a) (caY k a) (v j) (v (j+1))) :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ᶠ i in atTop,
      let μ := fittedSlope (abscissa (robinPower k) a) (caY k a) v hv hv0 i
      b*Real.exp (-robinLogTime a i/2) ≤ μ-(Real.exp γ)^k ∧
        μ-(Real.exp γ)^k ≤ B*Real.exp (-robinLogTime a i/2) := by
  obtain ⟨b,B,hb,hB,H⟩ := ca_robin_support_excess_bounds ha hz hsc hk hc hC hRam
  obtain ⟨J,hJ⟩ := eventually_atTop.mp H
  refine ⟨b,B,hb,hB,?_⟩
  filter_upwards [eventually_ge_atTop (v J)] with i hi
  obtain ⟨j,hji,hij⟩ := index_in_contact_gap hv (show v 0 ≤ i by simp [hv0])
  have hj : J ≤ j := by
    by_contra! h
    exact (not_lt_of_ge ((hv.monotone (Nat.succ_le_of_lt h)).trans hi)) hij
  have hleft : J ≤ v j := hj.trans hv.le_apply
  have hright : J ≤ v (j+1) := hleft.trans (hv.monotone (Nat.le_succ j))
  have hx := abscissa_strict ha (robinPower_regular hk)
  have hl' := adjacent_chord_supports hx (hf j)
  have hv' := chord_supports_at_right hx (hf j).1 hl'
  dsimp only
  rw [fittedSlope_eq_secant hv hv0 hji hij]
  constructor
  · exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by have := (robinLogTime_strictMono ha).monotone hji; linarith)) hb.le).trans (hJ _ hleft _ hl').1
  · exact (hJ _ hright _ hv').2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by have := (robinLogTime_strictMono ha).monotone hij.le; linarith)) hB.le)

theorem robinDeficit_tendsto_zero_of_ramanujan {a : ℕ → ℕ} {z : ℕ → ℝ} {γ c C : ℝ} {k : ℕ}
    (ha : CATailEnumeration a) (hsc : CAThresholdScales a z γ) (hk : 0 < k)
    (hc : 0 < c) (hC : c ≤ C) (hRam : CARamanujanOrderOneBounds a γ c C) :
    CARobinDeficitLimit a γ k := by
  obtain ⟨b,B,hb,hB,H⟩ := robinDeficit_bounds_of_order_one ha hsc hk hc hC hRam
  have Hscale : Tendsto (robinDeficitScale k) atTop (𝓝 0) := by
    refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (↑(k-1 : ℕ)) (1/2) (by norm_num)).congr ?_
    intro u
    rw [robinDeficitScale,Real.rpow_natCast,show -(1/2 : ℝ)*u = -u/2 by ring]
  have HU := (Hscale.comp (robinLogTime_tendsto_atTop ha)).const_mul B
  rw [mul_zero] at HU
  apply tendsto_const_nhds.squeeze' HU
  · exact H.mono fun i hi => (mul_nonneg hb.le
      (mul_nonneg (pow_nonneg (robinLogTime_pos ha i).le _) (Real.exp_nonneg _))).trans hi.1
  · exact H.mono fun _ hi => hi.2


/-- The order-one Ramanujan lower and upper limiting constants. -/
def ramanujanLowerConstant (γ : ℝ) : ℝ :=
  Real.exp γ*(2*Real.sqrt 2-4-γ+Real.log (4*Real.pi))

def ramanujanUpperConstant (γ : ℝ) : ℝ :=
  Real.exp γ*(2*Real.sqrt 2+γ-Real.log (4*Real.pi))

def CARamanujanAsymptoticBounds (a : ℕ → ℕ) (γ c C : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ i in atTop,
    c-ε ≤ (Real.exp γ*robinLogTime a i-rho (a i))/Real.exp (-robinLogTime a i/2) ∧
      (Real.exp γ*robinLogTime a i-rho (a i))/Real.exp (-robinLogTime a i/2) ≤ C+ε

theorem CARamanujanAsymptoticBounds.to_coarse {a : ℕ → ℕ} {γ c C : ℝ} (hc : 0 < c)
    (h : CARamanujanAsymptoticBounds a γ c C) :
    CARamanujanOrderOneBounds a γ (c/2) (C+c/2) := by
  filter_upwards [h (c/2) (half_pos hc)] with i hi
  have he := Real.exp_pos (-robinLogTime a i/2)
  exact ⟨(le_div_iff₀ he).mp ((show c/2 = c-c/2 by ring).trans_le hi.1),
    (div_le_iff₀ he).mp hi.2⟩

private theorem fixed_order_normalized_deficit_bounds {a : ℕ → ℕ} {z : ℕ → ℝ} {γ c C : ℝ}
    {k : ℕ} (ha : CATailEnumeration a) (hsc : CAThresholdScales a z γ) (hk : 0 < k)
    (hc : 0 < c) (hC : c ≤ C) (hRam : CARamanujanAsymptoticBounds a γ c C) :
    ∀ ε > (0 : ℝ), ∀ᶠ i in atTop,
      c-ε ≤ robinDeficit k γ a i /
        (((k : ℝ)*(Real.exp γ)^(k-1))*robinDeficitScale k (robinLogTime a i)) ∧
      robinDeficit k γ a i /
        (((k : ℝ)*(Real.exp γ)^(k-1))*robinDeficitScale k (robinLogTime a i)) ≤ C+ε := by
  intro ε hε
  let δ := min (c/2) (min 1 (ε/(C+2)))
  have hC0 := hc.trans_le hC
  have hδ : 0 < δ := lt_min (half_pos hc) (lt_min zero_lt_one (by positivity))
  have hδ₁ : δ ≤ 1 := (min_le_right ..).trans (min_le_left ..)
  have hδc : δ ≤ c/2 := min_le_left ..
  have hδε : δ ≤ ε/(C+2) := (min_le_right ..).trans (min_le_right ..)
  have hδE : δ*(C+2) ≤ ε := (le_div_iff₀ (by positivity)).mp hδε
  have HC := (ramanujanOrderCoefficient_tendsto_one ha hsc hk).eventually
    (Metric.ball_mem_nhds _ hδ)
  filter_upwards [hRam δ hδ,HC] with i hi hi'
  let u := robinLogTime a i
  let q := (Real.exp γ*u-rho (a i))/Real.exp (-u/2)
  let A := ramanujanOrderCoefficient a γ k i
  let K := (k : ℝ)*(Real.exp γ)^(k-1)
  have hK : 0 < K := mul_pos (Nat.cast_pos.mpr hk) (pow_pos (Real.exp_pos _) _)
  have hp : 0 < u^(k-1) := pow_pos (robinLogTime_pos ha i) _
  have sq : 0 ≤ q := (show 0 ≤ c-δ by linarith only [hδc,hc]).trans hi.1
  change |A-1| < δ at hi'
  have he : robinDeficit k γ a i/(K*robinDeficitScale k u) = q*A := by
    have H := robinDeficit_eq_order_one_mul ha γ hk i
    change robinDeficit k γ a i = (Real.exp γ*u-rho (a i))*(K*u^(k-1))*A at H
    rw [H]
    unfold q robinDeficitScale
    field_simp [hK.ne',hp.ne',Real.exp_ne_zero]
  change c-ε ≤ robinDeficit k γ a i/(K*robinDeficitScale k u) ∧
    robinDeficit k γ a i/(K*robinDeficitScale k u) ≤ C+ε
  rw [he]
  have hdiff : |q*A-q| ≤ δ*(C+1) := by
    rw [show q*A-q = q*(A-1) by ring,abs_mul,abs_of_nonneg sq]
    exact mul_comm (C+1) δ ▸ mul_le_mul
      (show q ≤ C+1 from hi.2.trans (add_le_add le_rfl hδ₁)) hi'.le
      (abs_nonneg _) (by positivity)
  have hlo : c-δ ≤ q := hi.1
  have hhi : q ≤ C+δ := hi.2
  exact ⟨by linarith only [hlo,(abs_le.mp hdiff).1,hδE],by linarith only [hhi,(abs_le.mp hdiff).2,hδE]⟩

/-- A positive subsequential limit of adjacent-contact gaps satisfies
the sharp Ramanujan midpoint inequality. -/
theorem ca_robin_gap_limit_sharp {a : ℕ → ℕ} {z : ℕ → ℝ} {γ c C R : ℝ} {k : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hk : 0 < k) (hc : 0 < c) (hC : c ≤ C)
    (hRam : CARamanujanAsymptoticBounds a γ c C) {l r : ℕ → ℕ}
    (hl : Tendsto l atTop atTop)
    (hface : ∀ i, AdjacentContacts (abscissa (robinPower k) a) (caY k a) (l i) (r i))
    (hR : 0 < R) (hgap : Tendsto (fun i => robinLogTime a (r i)-robinLogTime a (l i)) atTop (𝓝 R)) :
    R ≤ 4*Real.arcosh (C/c) := by
  let u := robinLogTime a
  let d := robinDeficit k γ a
  let S := robinDeficitScale k
  let K := (k : ℝ)*(Real.exp γ)^(k-1)
  have hK : 0 < K := mul_pos (Nat.cast_pos.mpr hk) (pow_pos (Real.exp_pos _) _)
  let X := abscissa (robinPower k) a
  obtain ⟨j,hj,hsample⟩ := ca_robin_mesh_sampling ha hz hsc
  have hlt : Tendsto (fun i => u (l i)) atTop atTop := (robinLogTime_tendsto_atTop ha).comp hl
  have hrt : Tendsto r atTop atTop := tendsto_atTop_mono (fun i => (hface i).1.le) hl
  let T (i : ℕ) := u (l i)+(u (r i)-u (l i))/2
  have hT : Tendsto T atTop atTop := hlt.atTop_add (hgap.div_const 2)
  let m (i : ℕ) := j (T i)
  have hm := hj.comp hT
  have hmoff : Tendsto (fun i => u (m i)-u (l i)) atTop (𝓝 (R/2)) := by
    have H := (hsample.comp hT).add (hgap.div_const 2)
    rw [zero_add] at H
    exact H.congr (fun i => by dsimp [Function.comp_def,m,T,u]; ring)
  let θ (i : ℕ) := (X (m i)-X (l i))/(X (r i)-X (l i))
  have hθ : Tendsto θ atTop (𝓝 (1/2)) := by
    have H := (fixed_shift_pow_difference k hlt hmoff).div (fixed_shift_pow_difference k hlt hgap)
      (mul_pos (Nat.cast_pos.mpr hk) hR).ne'
    rw [show (k : ℝ)*(R/2)/((k : ℝ)*R) = 1/2 by
      field_simp [(Nat.cast_pos.mpr hk).ne',hR.ne']] at H
    refine H.congr (fun i => ?_)
    have hp := pow_pos (robinLogTime_pos ha (l i)) (k-1)
    have hw : X (r i)-X (l i) ≠ 0 :=
      (sub_pos.mpr (abscissa_strict ha (robinPower_regular hk) (hface i).1)).ne'
    change ((X (m i)-X (l i))/(u (l i))^(k-1))/
      ((X (r i)-X (l i))/(u (l i))^(k-1)) = θ i
    unfold θ
    field_simp [hp.ne',hw]
    exact mul_div_cancel_right₀ _ (show (u (l i))^(k-1) ≠ 0 from hp.ne')
  have hθ01 : ∀ᶠ i in atTop, 0 ≤ θ i ∧ θ i ≤ 1 := by
    filter_upwards [hθ.eventually (Ioo_mem_nhds (by norm_num : (0 : ℝ) < 1/2)
      (by norm_num : (1/2 : ℝ) < 1))] with i hi
    exact ⟨hi.1.le,hi.2.le⟩
  have hnormr := fixed_shift_deficit_scale k hlt hgap
  have hnormm := fixed_shift_deficit_scale k hlt hmoff
  have hineq (ε : ℝ) (hε : 0 < ε) :
      (c-ε)*(1+Real.exp (-R/2))/2 ≤ (C+ε)*Real.exp (-R/4) := by
    let B (i : ℕ) := (1-θ i)*(c-ε)+θ i*((c-ε)*(S (u (r i))/S (u (l i))))
    let D (i : ℕ) := (C+ε)*(S (u (m i))/S (u (l i)))
    have hlimB : Tendsto B atTop (𝓝 ((1-1/2)*(c-ε)+(1/2)*((c-ε)*Real.exp (-R/2)))) :=
      ((hθ.const_sub 1).mul tendsto_const_nhds).add (hθ.mul (hnormr.const_mul (c-ε)))
    have hlimD : Tendsto D atTop (𝓝 ((C+ε)*Real.exp (-R/4))) := by
      have H := hnormm.const_mul (C+ε)
      rwa [show -(R/2)/2 = -R/4 by ring] at H
    have hBounds := fixed_order_normalized_deficit_bounds ha hsc hk hc hC hRam ε hε
    have hBD : ∀ᶠ i in atTop, B i ≤ D i := by
      filter_upwards [hl.eventually hBounds,hrt.eventually hBounds,hm.eventually hBounds,hθ01]
        with i hli hri hmi hθi
      have hP (n : ℕ) : 0 < K*S (u n) :=
        mul_pos hK (mul_pos (pow_pos (robinLogTime_pos ha n) _) (Real.exp_pos _))
      have h₁ := (le_div_iff₀ (hP (l i))).mp hli.1
      have h₂ := (le_div_iff₀ (hP (r i))).mp hri.1
      have h₃ := (div_le_iff₀ (hP (m i))).mp hmi.2
      have hd := robin_deficit_ge_chord_of_adjacent_contacts ha hk γ (hface i) (m i)
      change (1-θ i)*d (l i)+θ i*d (r i) ≤ d (m i) at hd
      have H := (add_le_add (mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr hθi.2))
        (mul_le_mul_of_nonneg_left h₂ hθi.1)).trans (hd.trans h₃)
      have hS (n : ℕ) : 0 < S (u n) := mul_pos (pow_pos (robinLogTime_pos ha n) _) (Real.exp_pos _)
      have eB : B i*(K*S (u (l i))) =
        (1-θ i)*((c-ε)*(K*S (u (l i))))+θ i*((c-ε)*(K*S (u (r i)))) := by
        unfold B
        field_simp [(hS (l i)).ne']
      have eD : D i*(K*S (u (l i))) = (C+ε)*(K*S (u (m i))) := by
        unfold D
        field_simp [(hS (l i)).ne']
      exact (le_of_mul_le_mul_right (show B i*(K*S (u (l i))) ≤ D i*(K*S (u (l i))) by
        rwa [eB,eD]) (hP (l i)))
    have H := le_of_tendsto_of_tendsto hlimB hlimD hBD
    linarith only [H]
  have HL : Tendsto (fun ε : ℝ => (c-ε)*(1+Real.exp (-R/2))/2) (𝓝[>] 0)
      (𝓝 (c*(1+Real.exp (-R/2))/2)) := by
    have H : ContinuousAt (fun ε : ℝ => (c-ε)*(1+Real.exp (-R/2))/2) 0 := by fun_prop
    simpa only [sub_zero] using H.continuousWithinAt.tendsto
  have HR : Tendsto (fun ε : ℝ => (C+ε)*Real.exp (-R/4)) (𝓝[>] 0)
      (𝓝 (C*Real.exp (-R/4))) := by
    have H : ContinuousAt (fun ε : ℝ => (C+ε)*Real.exp (-R/4)) 0 := by fun_prop
    simpa only [add_zero] using H.continuousWithinAt.tendsto
  apply robin_gap_bound_of_midpoint_inequality hc hC hR.le
  apply le_of_tendsto_of_tendsto HL HR
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact hineq ε hε

theorem ca_robin_adjacent_gap_sharp {a : ℕ → ℕ} {z : ℕ → ℝ} {γ c C : ℝ} {k : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hk : 0 < k) (hc : 0 < c) (hC : c ≤ C)
    (hRam : CARamanujanAsymptoticBounds a γ c C) :
    ∀ ε > (0 : ℝ), ∀ᶠ l in atTop, ∀ r,
      AdjacentContacts (abscissa (robinPower k) a) (caY k a) l r →
        robinLogTime a r-robinLogTime a l ≤ 4*Real.arcosh (C/c)+ε := by
  intro ε hε
  obtain ⟨B,hB,h⟩ := ca_robin_adjacent_gap_bounded ha hz hsc hk (half_pos hc)
    (by linarith only [hc,hC]) (hRam.to_coarse hc)
  obtain ⟨J,hJ⟩ := eventually_atTop.mp h
  by_contra hf
  rw [eventually_atTop] at hf
  push Not at hf
  choose l hl r hface hbad using fun N : ℕ => hf (max N J)
  let u := robinLogTime a
  let g (i : ℕ) := u (r i)-u (l i)
  have hc' : 1 ≤ C/c := (le_div_iff₀ hc).mpr (by simpa using hC)
  have hb : ∀ i, g i ∈ Icc (4*Real.arcosh (C/c)+ε) B := fun i =>
    ⟨(hbad i).le,hJ (l i) ((le_max_right ..).trans (hl i)) (r i) (hface i)⟩
  obtain ⟨R,hR,σ,hσ,hlim⟩ := isCompact_Icc.tendsto_subseq hb
  have hR0 : 0 < R := (by linarith only [hε,Real.arcosh_nonneg hc'] :
    0 < 4*Real.arcosh (C/c)+ε).trans_le hR.1
  have H := ca_robin_gap_limit_sharp ha hz hsc hk hc hC hRam
    ((tendsto_atTop_mono (fun i => (le_max_left ..).trans (hl i)) tendsto_id).comp hσ.tendsto_atTop)
    (fun i => hface (σ i)) hR0 hlim
  linarith only [H,hR.1,hε]


private theorem fullContactCount_ge_of_enumeration {x y : ℕ → ℝ} {v : ℕ → ℕ}
    (hv : StrictMono v) {N j : ℕ} (hj : v j ≤ N)
    (hcontact : ∀ i, IsContact x y (v i)) :
    j-1 ≤ fullContactCount x y N := by
  classical
  unfold fullContactCount
  rw [← Finset.card_range (j-1)]
  refine Finset.card_le_card_of_injOn (fun i => v (i+1)) ?_ ?_
  · intro i hi
    have H := Finset.mem_range.mp hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((hv (show i+1 < j by omega)).trans_le hj),
      (Nat.zero_le _).trans_lt (hv (Nat.succ_pos i)),hcontact (i+1)⟩
  · intro i _ j' _ he
    exact Nat.succ.inj (hv.injective he)

theorem ca_robin_contact_count_log_lower {a : ℕ → ℕ} {z : ℕ → ℝ} {γ c C : ℝ} {k : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hk : 0 < k) (hc : 0 < c) (hC : c ≤ C)
    (hRam : CARamanujanOrderOneBounds a γ c C) (hRobin : StrictRobinOnTail a γ) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ N : ℕ in atTop,
      b*Real.log (N : ℝ) ≤
        (fullContactCount (abscissa (robinPower k) a) (caY k a) N : ℝ) := by
  let x := abscissa (robinPower k) a
  let y := caY k a
  let u := robinLogTime a
  have hdef := robinDeficit_tendsto_zero_of_ramanujan ha hsc hk hc hC hRam
  have hcof := ca_max_preserving_cofinal ha hk hRobin hdef
  obtain ⟨v,hv,hv0,hface,_⟩ := exists_complete_face_enumeration (abscissa_strict ha (robinPower_regular hk))
    (caY_strictMono ha hk) (fun N => by
      obtain ⟨i,hi,hi'⟩ := hcof N
      exact ⟨i,hi,maxPreservingContact_contact hi'⟩)
  obtain ⟨B,hB,H⟩ := ca_robin_adjacent_gap_bounded ha hz hsc hk hc hC hRam
  obtain ⟨J,hJ⟩ := eventually_atTop.mp H
  let D := B+1
  have hD : 0 < D := by dsimp [D]; linarith
  have hstep (i : ℕ) (hi : J ≤ i) : u (v (i+1))-u (v i) ≤ D :=
    (hJ (v i) (hi.trans hv.le_apply) _ (hface i)).trans (by dsimp [D]; linarith)
  have htel (i : ℕ) (hi : J ≤ i) : u (v i) ≤ u (v J)+D*((i-J : ℕ) : ℝ) := by
    induction i, hi using Nat.le_induction with
    | base => simp
    | succ i hi ih =>
      have he : i+1-J = (i-J)+1 := by omega
      rw [he,Nat.cast_succ,mul_add,mul_one]
      linarith only [ih,hstep i hi]
  have hlarge : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ)-1 ≤ u N := by
    have hidx : Tendsto caIndexLog atTop atTop :=
      Real.tendsto_log_atTop.comp (tendsto_atTop_mono
        (fun n : ℕ => show (n : ℝ) ≤ (n : ℝ)+2 by linarith) tendsto_natCast_atTop_atTop)
    filter_upwards [hsc.abscissa.eventually (Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)),
      hidx.eventually_ge_atTop 1,eventually_ge_atTop (1 : ℕ)] with N h hidxN hN
    change -1 < u N-(caIndexLog N+Real.log (caIndexLog N)) at h
    have H : Real.log (N : ℝ) ≤ caIndexLog N :=
      Real.log_le_log (Nat.cast_pos.mpr hN) (le_add_of_nonneg_right (by norm_num))
    linarith only [h,H,Real.log_nonneg hidxN]
  have htop : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨1/(2*D),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (v J),hlarge,
    htop.eventually_ge_atTop (2*(u (v J)+2*D+1))] with N hN hlog hlarge'
  obtain ⟨i,hi,hi'⟩ := index_in_contact_gap hv (show v 0 ≤ N by simp [hv0])
  have hiJ : J ≤ i := by
    by_contra! h
    exact (not_lt_of_ge ((hv.monotone (Nat.succ_le_of_lt h)).trans hN)) hi'
  have hu := (robinLogTime_strictMono ha).monotone hi'.le
  have hsum := htel (i+1) (hiJ.trans (Nat.le_succ i))
  have hs : ((i+1-J : ℕ) : ℝ) ≤ ((i-1 : ℕ) : ℝ)+2 := by
    have H : i+1-J ≤ (i-1)+2 := by omega
    exact_mod_cast H
  have H := (Nat.cast_le (α := ℝ)).mpr (fullContactCount_ge_of_enumeration hv hi
    (fun j => (hface j).2.1))
  have HD := mul_le_mul_of_nonneg_left (hs.trans (add_le_add H (le_refl (2 : ℝ)))) hD.le
  change 1/(2*D)*Real.log (N : ℝ) ≤ (fullContactCount x y N : ℝ)
  rw [one_div,mul_comm,← div_eq_mul_inv]
  apply (div_le_iff₀ (by positivity : 0 < 2*D)).mpr
  linarith only [hlog,hu,hsum,HD,hlarge',
    show D*((fullContactCount x y N : ℝ)+2) = D*(fullContactCount x y N : ℝ)+2*D by ring,
    show (fullContactCount x y N : ℝ)*(2*D) = 2*(D*(fullContactCount x y N : ℝ)) by ring]

end
end PaperIII
