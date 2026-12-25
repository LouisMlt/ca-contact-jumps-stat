import PaperIII.QuantitativeCAInputs
import PaperIII.RobinHull

/-! The unconditional CA deficit limit and the finite-hull consequence
of a Robin counterexample on the comparison tail. -/
open CAFrequency FixedLevelFaithful Filter Set
open scoped Topology
namespace PaperIII
noncomputable section

private theorem pow_mul_unconditional_error_tendsto_zero {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Tendsto (fun u => u^k*unconditionalCAError c u) atTop (𝓝 0) := by
  refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2*(k : ℝ)) c hc).comp
    Real.tendsto_sqrt_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
  change (Real.sqrt u)^(2*(k : ℝ))*Real.exp (-c*Real.sqrt u) = _
  rw [Real.rpow_mul (Real.sqrt_nonneg u),Real.rpow_two,Real.sq_sqrt hu,Real.rpow_natCast]
  rfl

/-- The unconditional endpoint estimates imply the deficit limit at every
fixed order, on the full sequence used for the Robin hull. -/
theorem ca_robin_deficit_of_unconditional_log_scales {a : ℕ → ℕ} {z : ℕ → ℝ} {γ c : ℝ} {k : ℕ}
    (ha : CATailEnumeration a) (hsc : CAThresholdScales a z γ) (hc : 0 < c)
    (hquant : CAQuantitativeLogScales a z γ (unconditionalCAError c)) :
    CARobinDeficitLimit a γ k := by
  obtain ⟨C,hC,H⟩ := hquant
  let U (i : ℕ) := Real.log (z i)
  let u (i : ℕ) := Real.log (time a i)
  let r (i : ℕ) := Real.log (rho (a i))-(γ+Real.log (U i))
  let E := Real.exp γ
  let D := E*(2+Real.exp 1)
  let ε := unconditionalCAError c
  have hE : 0 < E := Real.exp_pos _
  have hD : 0 < D := by dsimp [D]; positivity
  have hU := tendsto_logThreshold_atTop hsc
  have he₀ : Tendsto ε atTop (𝓝 0) := by
    simpa only [pow_zero,one_mul] using pow_mul_unconditional_error_tendsto_zero hc 0
  have he : Tendsto (fun i => ε (U i)) atTop (𝓝 0) := he₀.comp hU
  have hzero := he.const_mul C
  rw [mul_zero] at hzero
  have hsmall := hzero.eventually (Iio_mem_nhds zero_lt_one)
  have hm := (((pow_mul_unconditional_error_tendsto_zero hc (k+1)).comp hU).const_mul
    (3*C*E*k*D^k))
  rw [mul_zero] at hm
  unfold CARobinDeficitLimit
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine tendsto_const_nhds.squeeze' hm (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [H,hU.eventually_ge_atTop (max 1 D⁻¹),hsmall] with i hi hUi hCi
  have hu₁ : 1 ≤ U i := (le_max_left ..).trans hUi
  have hDU : 1 ≤ D*U i := by
    have H := mul_le_mul_of_nonneg_left ((le_max_right 1 _).trans (show max 1 D⁻¹ ≤ U i from hUi)) hD.le
    rwa [mul_inv_cancel₀ hD.ne'] at H
  change C*ε (U i) < 1 at hCi
  have hR : |r i| ≤ C*ε (U i) := hi.2
  have hu : 0 < u i := zero_lt_one.trans (log_gt_one_on_tail (time_ge ha i))
  have hpos := rho_pos ((tail_state_allowed ha i).1.choose_spec.1)
  have heq : rho (a i) = E*U i*Real.exp (r i) := by
    dsimp only [r]
    rw [Real.exp_sub,Real.exp_add,Real.exp_log (zero_lt_one.trans_le hu₁),Real.exp_log hpos]
    unfold E
    field_simp [hE.ne',show U i ≠ 0 from (zero_lt_one.trans_le hu₁).ne']
  have huU : u i ≤ 2*U i := by
    have H := (le_abs_self (u i-U i)).trans hi.1
    change u i-U i ≤ C*ε (U i) at H
    linarith only [H,hCi,hu₁]
  have hpe : rho (a i) ≤ D*U i := by
    have H := Real.exp_le_exp.mpr ((le_abs_self (r i)).trans (hR.trans hCi.le))
    rw [heq]
    have h := mul_le_mul_of_nonneg_left H (mul_nonneg hE.le (zero_le_one.trans hu₁))
    dsimp [D]
    nlinarith only [h, mul_nonneg hE.le (zero_le_one.trans hu₁)]
  have hre : E*u i ≤ D*U i := by
    have H := mul_le_mul_of_nonneg_left huU hE.le
    dsimp [D]
    nlinarith only [H,mul_nonneg (mul_nonneg hE.le (Real.exp_pos 1).le) (zero_le_one.trans hu₁)]
  have hdiff : |rho (a i)-E*u i| ≤ 3*C*E*(U i*ε (U i)) := by
    have h₁ := (Real.abs_exp_sub_one_le (hR.trans hCi.le)).trans
      (mul_le_mul_of_nonneg_left hR (by norm_num))
    have h₂ : |U i-u i| ≤ C*ε (U i) := by
      rw [abs_sub_comm]
      exact hi.1
    have eq : rho (a i)-E*u i = E*U i*(Real.exp (r i)-1)+E*(U i-u i) := by rw [heq]; ring
    rw [eq]
    refine (abs_add_le ..).trans ?_
    simp only [abs_mul,abs_of_pos hE,abs_of_pos (zero_lt_one.trans_le hu₁)]
    have H₁ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg hE.le (zero_le_one.trans hu₁))
    have H₂ := mul_le_mul_of_nonneg_left h₂ hE.le
    have H₃ : ε (U i) ≤ U i*ε (U i) := le_mul_of_one_le_left (Real.exp_pos _).le hu₁
    nlinarith only [H₁,H₂,mul_le_mul_of_nonneg_left H₃ (mul_nonneg hE.le hC)]
  have hpow : max |rho (a i)| |E*u i|^(k-1) ≤ (D*U i)^k := by
    rw [abs_of_pos hpos,abs_of_pos (mul_pos hE hu)]
    exact (pow_le_pow_left₀ (hpos.le.trans (le_max_left ..)) (max_le hpe hre) _).trans
      (pow_le_pow_right₀ hDU (Nat.sub_le ..))
  change |E^k*(u i)^k-rho (a i)^k| ≤ _
  rw [← mul_pow,abs_sub_comm]
  refine (abs_pow_sub_pow_le (a := rho (a i)) (b := E*u i) (n := k)).trans ?_
  have hε : 0 ≤ ε (U i) := Real.exp_nonneg _
  have hU₀ : 0 ≤ U i := zero_le_one.trans hu₁
  have hF := mul_le_mul (mul_le_mul_of_nonneg_right hdiff (Nat.cast_nonneg k)) hpow
    (pow_nonneg ((abs_nonneg _).trans (le_max_left ..)) _) (by positivity)
  refine hF.trans_eq ?_
  change (3*C*E*(U i*ε (U i))*(k : ℝ))*(D*U i)^k =
    3*C*E*k*D^k*((U i)^(k+1)*ε (U i))
  rw [mul_pow,pow_succ]
  ring


/-- A Robin violation at a comparison state makes the unrestricted
Robin hull finite. The same prefix contains every restricted contact. -/
theorem ca_robin_hulls_bounded_of_violation {a : ℕ → ℕ} {γ : ℝ} {k m : ℕ}
    (ha : CATailEnumeration a) (hk : 0 < k) (hdeficit : CARobinDeficitLimit a γ k)
    (hbad : Real.exp γ*Real.log (time a m) < rho (a m)) :
    ∃ N, ∀ i ≥ N, ¬contact (abscissa (robinPower k) a) (caY k a) i ∧
      ¬maxPreservingContact (abscissa (robinPower k) a) (caY k a) i := by
  let X := abscissa (robinPower k) a
  let Y := caY k a
  let L := (Real.exp γ)^k
  let D (i : ℕ) := Y i-L*X i
  have hx : Tendsto X atTop atTop :=
    (tendsto_pow_atTop hk.ne').comp (Real.tendsto_log_atTop.comp (time_top ha))
  have hsX : StrictMono X := abscissa_strict ha (robinPower_regular hk)
  have hzero : Tendsto D atTop (𝓝 0) := by
    unfold CARobinDeficitLimit at hdeficit
    simpa only [neg_sub,neg_zero] using hdeficit.neg
  have hpos : 0 < D m := by
    have H := pow_lt_pow_left₀ hbad
      (mul_nonneg (Real.exp_pos γ).le ((log_gt_one_on_tail (time_ge ha m)).le.trans' zero_le_one))
      hk.ne'
    simpa only [D,Y,L,X,caY,FixedLevelFaithful.Y,abscissa,robinPower,mul_pow,sub_pos] using H
  have hn : ∀ᶠ i in atTop, D i < D m ∧ m ≤ i :=
    (hzero.eventually (Iio_mem_nhds hpos)).and (eventually_ge_atTop m)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hn
  refine ⟨N,fun i hi => ?_⟩
  have hnot : ¬contact X Y i := by
    rintro ⟨_,s,hs⟩
    have hsL : L ≤ s := by
      by_contra! h
      have htop := ((hx.const_mul_atTop (sub_pos.mpr h)).atTop_add hzero).congr
        (show ∀ j, (L-s)*X j+D j = Y j-s*X j from fun _ => by dsimp [D]; ring)
      obtain ⟨j,hj⟩ := (htop.eventually_gt_atTop (Y i-s*X i)).exists
      have ht := hs.2 j
      change Y j ≤ Y i+(X j-X i)*s at ht
      linarith only [ht,hj,show (X j-X i)*s = s*X j-s*X i by ring]
    have h := hs.2 m
    change Y m ≤ Y i+(X m-X i)*s at h
    obtain ⟨hD,hm⟩ := hN i hi
    have H := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hsX.monotone hm)) (sub_nonneg.mpr hsL)
    change Y i-L*X i < Y m-L*X m at hD
    nlinarith only [H,h,hD]
  exact ⟨hnot,fun h => hnot (maxPreservingContact_contact h)⟩

end
end PaperIII
