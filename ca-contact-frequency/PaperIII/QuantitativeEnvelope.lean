import PaperIII.CleanExpansion
import CAFrequency.CAReversal
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Lemma 4. Quantitative CA estimates enter at the endpoints. The
mean-value step and the transfer of their error to the slope are proved here. -/
open Filter Set CAFrequency FixedLevelFaithful
open scoped Topology
namespace PaperIII
noncomputable section

/-- Quantitative endpoint estimates on the full comparison sequence,
expressed in the logarithms used in the slope calculation. -/
def CAQuantitativeLogScales (a : ℕ → ℕ) (z : ℕ → ℝ) (γ : ℝ) (error : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop,
    |Real.log (time a i)-Real.log (z i)| ≤ C*error (Real.log (z i)) ∧
    |Real.log (rho (a i))-(γ+Real.log (Real.log (z i)))| ≤ C*error (Real.log (z i))

def unconditionalCAError (c u : ℝ) : ℝ := Real.exp (-c*Real.sqrt u)
def rhCAError (u : ℝ) : ℝ := u^2 * Real.exp (-u/2)

/-- The logarithm of the manuscript's envelope at log threshold `u`.
Here `exp u * deriv f (exp u)` is `F'(u)` for `F(u)=f(exp u)`. -/
def logSlopeEnvelope (f : ℝ → ℝ) (k : ℕ) (γ u : ℝ) : ℝ :=
  Real.log (k : ℝ)+(k : ℝ)*γ+((k : ℝ)-1)*Real.log u-u-Real.log (deriv f (Real.exp u))

theorem ca_general_slope_mean_value {a : ℕ → ℕ} {z : ℕ → ℝ} {k : ℕ} {f : ℝ → ℝ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z) (hf : Regular f) (i : ℕ) :
    ∃ v ∈ Ioo (time a i) (time a (i+1)),
      edgeSlope (abscissa f a) (caY k a) i =
        ((k : ℝ)*firstCritical (z i)) *
          Real.exp ((k : ℝ)*(Real.log (rho (a i))+firstCritical (z i)*(v-time a i))) / deriv f v := by
  let t := time a i
  let u := time a (i+1)
  let e := firstCritical (z i)
  let R := Real.log (rho (a i))
  let K := (k : ℝ)
  let G (v : ℝ) := Real.exp (K*(R+e*(v-t)))
  have hD (v : ℝ) : HasDerivAt G (Real.exp (K*(R+e*(v-t)))*(K*e)) v := by
    have H := ((((hasDerivAt_id v).sub_const t).const_mul e).const_add R).const_mul K |>.exp
    simpa only [G,id_eq,mul_one] using H
  have htu : t < u := time_strict ha (Nat.lt_succ_self i)
  obtain ⟨v,hv,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope G
    (fun s => Real.exp (K*(R+e*(s-t)))*(K*e)) htu
    (fun s _ => (hD s).continuousAt.continuousWithinAt) (fun s _ => hD s)
    f (deriv f) (hf.smooth.continuousOn.mono (fun _ hs => (time_ge ha i).trans hs.1))
    (fun s hs => hf.D ((time_ge ha i).trans_lt hs.1))
  have hexp (j : ℕ) : Real.exp (K * Real.log (rho (a j))) = caY k a j := by
    have h := rho_pos ((tail_state_allowed ha j).1.choose_spec.1)
    simp only [K,caY,Y,mul_comm (k : ℝ), ← Real.rpow_def_of_pos h,Real.rpow_natCast]
  have hGt : G t = caY k a i := by simp only [G,sub_self,mul_zero,add_zero,R,hexp]
  have hGu : G u = caY k a (i+1) := by
    have h := ca_threshold_log_increment hz i
    unfold G
    change Real.log (rho (a (i+1)))-R = e*(u-t) at h
    rw [← h,add_sub_cancel,hexp]
  refine ⟨v,hv,?_⟩
  have hwidth : 0 < f u-f t := sub_pos.mpr (abscissa_strict ha hf (Nat.lt_succ_self i))
  have hd := hf.pos v ((time_ge ha i).trans_lt hv.1)
  change (caY k a (i+1)-caY k a i)/(f u-f t) = (K*e)*G v/deriv f v
  apply (div_eq_div_iff hwidth.ne' hd.ne').mpr
  rw [hGt,hGu] at he
  exact he.symm.trans (by unfold G; ring)

private theorem normalized_threshold_log_bound {z : ℝ} (hz : 1 < z) :
    |Real.log (firstCritical z)+Real.log z+Real.log (Real.log z)| ≤ 1/z := by
  have hz0 := zero_lt_one.trans hz
  have hZ : 0 < 1+1/z := by positivity
  have hlog : 0 < Real.log (1+1/z) := Real.log_pos (by have := one_div_pos.mpr hz0; linarith)
  have hL : z/(z+1) ≤ z*Real.log (1+1/z) := by
    have H := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hZ) hz0.le
    convert H using 1
    field_simp [hz0.ne',hZ.ne',show z+1 ≠ 0 by positivity]
    ring
  have hU : z*Real.log (1+1/z) ≤ 1 := by
    have H := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hZ) hz0.le
    convert H using 1
    field_simp [hz0.ne']
    ring
  have hl := Real.log_le_log (div_pos hz0 (by positivity : 0 < z+1)) hL
  have hu := Real.log_le_log (mul_pos hz0 hlog) hU
  have h1 : z/(z+1) = (1+1/z)⁻¹ := by field_simp [hz0.ne',hZ.ne',show z+1 ≠ 0 by positivity]
  rw [h1,Real.log_inv] at hl
  rw [Real.log_one] at hu
  have he : Real.log (z*Real.log (1+1/z)) =
      Real.log (firstCritical z)+Real.log z+Real.log (Real.log z) := by
    unfold firstCritical
    rw [Real.log_mul hz0.ne' hlog.ne',Real.log_div hlog.ne' (Real.log_pos hz).ne']
    ring
  rw [← he]
  exact abs_le.mpr ⟨by linarith only [hl,Real.log_le_sub_one_of_pos hZ],
    hu.trans (one_div_pos.mpr hz0).le⟩

private theorem eventually_log_derivative_lipschitz {f : ℝ → ℝ} {κ : ℝ}
    (hf : Regular f) (hc : Tendsto (curvature f) atTop (𝓝 κ)) :
    ∃ T : ℝ, start < T ∧ ∀ u v : ℝ, T ≤ u → T ≤ v →
      |Real.log (deriv f v)-Real.log (deriv f u)| ≤ (|κ|+1)*|Real.log v-Real.log u| := by
  obtain ⟨L,hL⟩ := eventually_atTop.mp (hc.eventually (Metric.ball_mem_nhds _ zero_lt_one))
  let T := max L (start+1)
  have hT : start < T := (by linarith : start < start+1).trans_le (le_max_right ..)
  have H (u v : ℝ) (hu : T ≤ u) (huv : u < v) :
      |Real.log (deriv f v)-Real.log (deriv f u)| ≤ (|κ|+1)*|Real.log v-Real.log u| := by
    obtain ⟨c,hc,he⟩ := logD_change hf (hT.trans_le hu) huv
    have hh := hL c ((le_max_left ..).trans (hu.trans hc.1.le))
    have hnear : |curvature f c-κ| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq] using hh
    rw [he,abs_mul,abs_neg]
    exact mul_le_mul_of_nonneg_right ((abs_sub_abs_le_abs_sub _ _).trans_lt hnear |>.le |> fun h => by linarith)
      (abs_nonneg _)
  refine ⟨T,hT,fun u v hu hv => ?_⟩
  rcases lt_trichotomy u v with h | rfl | h
  · exact H u v hu h
  · simp
  · simpa only [abs_sub_comm (Real.log (deriv f u)) (Real.log (deriv f v)),
      abs_sub_comm (Real.log u) (Real.log v)] using H v u hv h

theorem ca_log_slope_quantitative_of_log_scales {a : ℕ → ℕ} {z : ℕ → ℝ}
    {γ κ : ℝ} {k : ℕ} {f error : ℝ → ℝ} (ha : CATailEnumeration a)
    (hz : SharedThresholdCoordinates a z) (hsc : CAThresholdScales a z γ)
    (hk : 0 < k) (hf : Regular f) (hc : Tendsto (curvature f) atTop (𝓝 κ))
    (hquant : CAQuantitativeLogScales a z γ error)
    (herror : ∀ᶠ u : ℝ in atTop, u*Real.exp (-u) ≤ error u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop,
      |Real.log (edgeSlope (abscissa f a) (caY k a) i) -
        logSlopeEnvelope f k γ (Real.log (z i))| ≤ C*error (Real.log (z i)) := by
  obtain ⟨C,hC,hQ⟩ := hquant
  obtain ⟨T,hT,hder⟩ := eventually_log_derivative_lipschitz hf hc
  let D := |κ|+1
  let K := (k : ℝ)
  refine ⟨1+K*(C+1)+D*(C+2),by positivity,?_⟩
  filter_upwards [hQ,(tendsto_logThreshold_atTop hsc).eventually herror,
    (tendsto_logThreshold_atTop hsc).eventually_ge_atTop 1,
    (tendsto_threshold_atTop hz hsc).eventually_ge_atTop T,
    (time_top ha).eventually_ge_atTop T,
    (tendsto_log_ca_state_div_threshold ha hz.2.1 hsc).eventually
      (Ioi_mem_nhds (show (1/2 : ℝ) < 1 by norm_num))]
    with i hi hE hU hzi hti ht
  let Z := z i
  let U := Real.log Z
  let E := error U
  have hK : 0 < K := Nat.cast_pos.mpr hk
  have hZ : 0 < Z := zero_lt_one.trans (hz.2.1 i)
  have hU0 : 0 < U := Real.log_pos (hz.2.1 i)
  have he : 0 < firstCritical Z := firstCritical_pos (hz.2.1 i)
  have hE' : U/Z ≤ E := by
    change U*Real.exp (-U) ≤ E at hE
    rw [Real.exp_neg,show Real.exp U = Z from Real.exp_log hZ] at hE
    simpa only [div_eq_mul_inv] using hE
  have hEz : 1/Z ≤ E := ((div_le_div_iff_of_pos_right hZ).mpr hU).trans hE'
  obtain ⟨v,hv,hs⟩ := ca_general_slope_mean_value (k := k) ha hz hf i
  let R := Real.log (rho (a i))+firstCritical Z*(v-time a i)
  have hvT := hti.trans hv.1.le
  have hdv := hf.pos v (hT.trans_le hvT)
  have hdZ := hf.pos Z (hT.trans_le hzi)
  have hw := ca_log_width_le_log_threshold ha hz i
  change time a (i+1)-time a i ≤ U at hw
  have hw' : 0 ≤ v-time a i ∧ v-time a i ≤ U := ⟨sub_nonneg.mpr hv.1.le,by linarith only [hv.2,hw]⟩
  have hR : |R-(γ+Real.log U)| ≤ (C+1)*E := by
    have hϕ : firstCritical Z*U ≤ 1/Z := by
      change (Real.log (1+1/Z)/U)*U ≤ _
      rw [div_mul_cancel₀ _ hU0.ne']
      linarith only [Real.log_le_sub_one_of_pos (show 0 < 1+1/Z by positivity)]
    have hϕ' := (mul_le_mul_of_nonneg_left hw'.2 he.le).trans (hϕ.trans hEz)
    rw [show R-(γ+Real.log U) = (Real.log (rho (a i))-(γ+Real.log U))+
      firstCritical Z*(v-time a i) by unfold R; ring]
    have hϕ'' : |firstCritical Z*(v-time a i)| ≤ E := by
      rwa [abs_of_nonneg (mul_nonneg he.le hw'.1)]
    exact (abs_add_le _ _).trans ((add_le_add hi.2 hϕ'').trans_eq (by
      change C*E+E = (C+1)*E
      ring))
  have huv : |Real.log v-Real.log (time a i)| ≤ 2*E := by
    have ht0 := start_pos.trans_le (time_ge ha i)
    have hv0 := ht0.trans hv.1
    have H := Real.log_le_sub_one_of_pos (div_pos hv0 ht0)
    rw [Real.log_div hv0.ne' ht0.ne'] at H
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log ht0 hv.1.le))]
    have hr : Z/2 < time a i := by
      change (1/2 : ℝ) < time a i/Z at ht
      have h := (lt_div_iff₀ hZ).mp ht
      linarith
    calc
      _ ≤ (v-time a i)/time a i := by rw [sub_div,div_self ht0.ne']; exact H
      _ ≤ U/(Z/2) := (div_le_div_of_nonneg_right hw'.2 ht0.le).trans
        (div_le_div_of_nonneg_left hU0.le (by positivity) hr.le)
      _ ≤ 2*E := by linarith only [hE',show U/(Z/2)=2*(U/Z) by ring]
  have hnear : |Real.log v-U| ≤ (C+2)*E := by
    have H := (abs_add_le (Real.log v-Real.log (time a i)) (Real.log (time a i)-U)).trans
      (add_le_add huv hi.1)
    rw [sub_add_sub_cancel] at H
    linarith only [H,show (C+2)*E=C*E+2*E by ring]
  have hferr : |Real.log (deriv f Z)-Real.log (deriv f v)| ≤ D*((C+2)*E) := by
    rw [abs_sub_comm (Real.log (deriv f Z)) (Real.log (deriv f v))]
    exact (hder Z v hzi hvT).trans (mul_le_mul_of_nonneg_left hnear (by positivity))
  have hnorm := (normalized_threshold_log_bound (hz.2.1 i)).trans hEz
  have heq : Real.log (edgeSlope (abscissa f a) (caY k a) i)-logSlopeEnvelope f k γ U =
      (Real.log (firstCritical Z)+U+Real.log U)+K*(R-(γ+Real.log U))+
        (Real.log (deriv f Z)-Real.log (deriv f v)) := by
    change edgeSlope (abscissa f a) (caY k a) i = (K*firstCritical Z)*Real.exp (K*R)/deriv f v at hs
    rw [hs, Real.log_div (mul_pos (mul_pos hK he) (Real.exp_pos _)).ne' hdv.ne',
      Real.log_mul (mul_pos hK he).ne' (Real.exp_ne_zero _), Real.log_mul hK.ne' he.ne',Real.log_exp]
    unfold logSlopeEnvelope
    change _ = _ + (Real.log (deriv f Z)-Real.log (deriv f v))
    rw [show Real.exp U = Z from Real.exp_log hZ]
    ring
  rw [heq]
  calc
    _ ≤ E+K*((C+1)*E)+D*((C+2)*E) := (abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add hnorm
        (by rw [abs_mul,abs_of_pos hK]; exact mul_le_mul_of_nonneg_left hR hK.le))) hferr)
    _ = _ := by ring

theorem logSlopeEnvelope_eq_log {f : ℝ → ℝ} {k : ℕ} {u : ℝ}
    (γ : ℝ) (hk : 0 < k) (hu : 0 < u) (hf : Regular f) (ht : start < Real.exp u) :
    logSlopeEnvelope f k γ u = Real.log
      ((k : ℝ) * (Real.exp γ)^k * u^(k-1) / deriv (fun v => f (Real.exp v)) u) := by
  have hd := ((hf.D ht).comp u (Real.hasDerivAt_exp u)).deriv
  change deriv (fun v => f (Real.exp v)) u = deriv f (Real.exp u)*Real.exp u at hd
  have hK : 0 < (k : ℝ) := by exact_mod_cast hk
  have hF := hf.pos (Real.exp u) ht
  rw [hd, Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul hK.ne' (by positivity), Real.log_pow, Real.log_pow, Real.log_exp,
    Real.log_mul hF.ne' (Real.exp_ne_zero _), Real.log_exp, Nat.cast_sub (by omega : 1 ≤ k)]
  simp only [logSlopeEnvelope,Nat.cast_one]
  ring

private theorem eventually_unconditional_rate {c : ℝ} (hc : 0 < c) :
    ∀ᶠ u : ℝ in atTop, u*Real.exp (-u) ≤ unconditionalCAError c u := by
  have ht : Tendsto (fun u : ℝ => u*Real.exp (-u/2)) atTop (𝓝 0) := by
    refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1/2) (by norm_num)).congr ?_
    intro u
    rw [Real.rpow_one, show -(1/2 : ℝ)*u = -u/2 by ring]
  filter_upwards [ht.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)),
    eventually_ge_atTop (4*c^2)] with u h₁ h₂
  have hu : 0 ≤ u := (by positivity : 0 ≤ 4*c^2).trans h₂
  have hs : 2*c ≤ Real.sqrt u := by
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hu]
    nlinarith only [h₂]
  have he : c*Real.sqrt u ≤ u/2 := by
    nlinarith only [mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg u),Real.sq_sqrt hu]
  calc
    u*Real.exp (-u) = (u*Real.exp (-u/2))*Real.exp (-u/2) := by
      rw [mul_assoc, ← Real.exp_add, show -u/2 + -u/2 = -u by ring]
    _ ≤ Real.exp (-u/2) := by simpa using mul_le_mul_of_nonneg_right h₁.le (Real.exp_nonneg _)
    _ ≤ unconditionalCAError c u := Real.exp_le_exp.mpr (by linarith only [he])

private theorem eventually_rh_rate : ∀ᶠ u : ℝ in atTop, u*Real.exp (-u) ≤ rhCAError u := by
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
  have h₀ : 0 ≤ u := zero_le_one.trans hu
  apply mul_le_mul _ (Real.exp_le_exp.mpr (by linarith only [h₀])) (Real.exp_nonneg _) (by positivity)
  simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right hu h₀

theorem ca_log_slope_quantitative_unconditional {a : ℕ → ℕ} {z : ℕ → ℝ}
    {γ κ c : ℝ} {k : ℕ} {f : ℝ → ℝ} (ha : CATailEnumeration a)
    (hz : SharedThresholdCoordinates a z) (hsc : CAThresholdScales a z γ)
    (hk : 0 < k) (hf : Regular f) (hc : Tendsto (curvature f) atTop (𝓝 κ))
    (hc' : 0 < c) (hquant : CAQuantitativeLogScales a z γ (unconditionalCAError c)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop,
      |Real.log (edgeSlope (abscissa f a) (caY k a) i) -
        logSlopeEnvelope f k γ (Real.log (z i))| ≤ C*unconditionalCAError c (Real.log (z i)) :=
  ca_log_slope_quantitative_of_log_scales ha hz hsc hk hf hc hquant
    (eventually_unconditional_rate hc')

theorem ca_log_slope_quantitative_of_rh_inputs {a : ℕ → ℕ} {z : ℕ → ℝ}
    {γ κ : ℝ} {k : ℕ} {f : ℝ → ℝ} (ha : CATailEnumeration a)
    (hz : SharedThresholdCoordinates a z) (hsc : CAThresholdScales a z γ)
    (hk : 0 < k) (hf : Regular f) (hc : Tendsto (curvature f) atTop (𝓝 κ))
    (hquant : CAQuantitativeLogScales a z γ rhCAError) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop,
      |Real.log (edgeSlope (abscissa f a) (caY k a) i) -
        logSlopeEnvelope f k γ (Real.log (z i))| ≤ C*rhCAError (Real.log (z i)) :=
  ca_log_slope_quantitative_of_log_scales ha hz hsc hk hf hc hquant eventually_rh_rate

end
end PaperIII
