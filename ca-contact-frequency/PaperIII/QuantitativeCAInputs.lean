import PaperIII.QuantitativeEnvelope
import PaperIII.QuantitativeEulerProduct

/-! Separating quantitative prime estimates from the CA endpoint bounds. -/
open CAFrequency FixedLevelFaithful Filter Set
open scoped Topology
namespace PaperIII
noncomputable section

/-- Quantitative prime estimates needed for the CA endpoints in Lemma 4.
Both statements use ordinary real cutoffs. -/
structure QuantitativePrimeEndpoints (γ : ℝ) (error : ℝ → ℝ) : Prop where
  chebyshev : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in atTop,
    |Chebyshev.theta x-x| ≤ C*x*error (Real.log x)
  mertens : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x in atTop,
    |logMertensProduct x-(γ+Real.log (Real.log x))| ≤ C*error (Real.log x)

private theorem abs_log_le_twice_abs_sub_one {x : ℝ} (hx : 1/2 ≤ x) :
    |Real.log x| ≤ 2*|x-1| := by
  have hx0 : 0 < x := by linarith
  have h₁ := Real.log_le_sub_one_of_pos hx0
  have h₂ := Real.one_sub_inv_le_log_of_pos hx0
  have hInv : x⁻¹ ≤ 2 := (inv_anti₀ (by norm_num : (0 : ℝ) < 1/2) hx).trans_eq (by norm_num)
  have he : x⁻¹-1 = (1-x)*x⁻¹ := by
    rw [sub_mul,one_mul,mul_inv_cancel₀ hx0.ne']
  have hb : 1-x ≤ |x-1| := by
    simpa only [neg_sub,neg_neg] using (neg_le_neg (neg_abs_le (x-1)))
  have h := (mul_le_mul_of_nonneg_right hb (inv_nonneg.mpr hx0.le)).trans
    (mul_le_mul_of_nonneg_left hInv (abs_nonneg _))
  rw [← he,mul_comm] at h
  exact abs_le.mpr ⟨by linarith only [h,h₂],by linarith only [h₁,le_abs_self (x-1),abs_nonneg (x-1)]⟩

/-- A quantitative Chebyshev bound and a quantitative Mertens bound transfer
to the full CA comparison sequence, with the supplied rate. -/
theorem ca_quantitative_log_scales_of_prime_endpoints {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ}
    {error : ℝ → ℝ} (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hpnt : PrimeCountingAsymptotic)
    (hprime : QuantitativePrimeEndpoints γ error)
    (herror : ∀ᶠ x : ℝ in atTop, (Real.sqrt x)⁻¹ ≤ error (Real.log x)) :
    CAQuantitativeLogScales a z γ error := by
  obtain ⟨C,hC,hθ⟩ := hprime.chebyshev
  obtain ⟨D,hD,hM⟩ := hprime.mertens
  have htop := tendsto_threshold_atTop hz hsc
  have hratio := tendsto_log_ca_state_div_threshold ha hz.2.1 hsc
  refine ⟨2*(13+C)+16+D,by positivity,?_⟩
  filter_upwards [htop.eventually_ge_atTop 4,htop.eventually hθ,htop.eventually hM,
    htop.eventually herror,ca_time_chebyshev_sharp_error hz hsc hpnt,
    hratio.eventually (Ioi_mem_nhds (by norm_num : (1/2 : ℝ) < 1))] with i hi hθ hM hE htime hratio
  let x := z i
  let E := error (Real.log x)
  let t := time a i
  change (Real.sqrt x)⁻¹ ≤ E at hE
  have hx : 0 < x := by linarith
  have hS := Real.sqrt_pos.mpr hx
  have ht : 0 < t := start_pos.trans_le (time_ge ha i)
  have hE0 : 0 ≤ E := (inv_nonneg.mpr hS.le).trans hE
  have hdiv : Real.sqrt x/x = (Real.sqrt x)⁻¹ := by
    field_simp [hx.ne',hS.ne']
    exact Real.sq_sqrt hx.le
  have hb : |t/x-1| ≤ (13+C)*E := by
    have H : |t-x| ≤ 13*Real.sqrt x + C*x*E := by
      have hh := abs_add_le (t-Chebyshev.theta x) (Chebyshev.theta x-x)
      rw [show t-Chebyshev.theta x+(Chebyshev.theta x-x)=t-x by ring] at hh
      exact hh.trans (add_le_add htime hθ)
    rw [← div_self hx.ne',← sub_div,abs_div,abs_of_pos hx]
    have h'' : (13*Real.sqrt x+C*x*E)/x = 13*(Real.sqrt x/x)+C*E := by
      field_simp [hx.ne']
    have h' := (div_le_div_of_nonneg_right H hx.le).trans_eq h''
    rw [hdiv] at h'
    exact h'.trans (by rw [add_mul]; exact add_le_add (mul_le_mul_of_nonneg_left hE (show (0 : ℝ) ≤ 13 by norm_num)) le_rfl)
  have hlog := (abs_log_le_twice_abs_sub_one (show 1/2 < t/x from hratio).le).trans
    (mul_le_mul_of_nonneg_left hb (by norm_num))
  rw [Real.log_div ht.ne' hx.ne',← mul_assoc] at hlog
  have hcorr := ca_log_mertens_correction hi (hz.2.2 i).1
  have hrho : |Real.log (rho (a i))-(γ+Real.log (Real.log x))| ≤ (16+D)*E := by
    have H := abs_add_le (Real.log (rho (a i))-logMertensProduct x)
      (logMertensProduct x-(γ+Real.log (Real.log x)))
    rw [show Real.log (rho (a i))-logMertensProduct x+
      (logMertensProduct x-(γ+Real.log (Real.log x))) =
      Real.log (rho (a i))-(γ+Real.log (Real.log x)) by ring]
      at H
    exact (H.trans (add_le_add hcorr hM)).trans (by
      rw [add_mul,div_eq_mul_inv]
      exact add_le_add (mul_le_mul_of_nonneg_left hE (show (0 : ℝ) ≤ 16 by norm_num)) le_rfl)
  exact ⟨hlog.trans (mul_le_mul_of_nonneg_right (by linarith) hE0),
    hrho.trans (mul_le_mul_of_nonneg_right (by linarith) hE0)⟩

private theorem inv_sqrt_eq_exp {x : ℝ} (hx : 0 < x) :
    (Real.sqrt x)⁻¹ = Real.exp (-(Real.log x)/2) := by
  rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hx,← Real.exp_neg]
  congr 1
  ring

theorem ca_unconditional_quantitative_log_scales_of_prime_endpoints {a : ℕ → ℕ} {z : ℕ → ℝ} {γ c : ℝ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z) (hsc : CAThresholdScales a z γ)
    (hpnt : PrimeCountingAsymptotic)
    (hprime : QuantitativePrimeEndpoints γ (unconditionalCAError c)) :
    CAQuantitativeLogScales a z γ (unconditionalCAError c) := by
  refine ca_quantitative_log_scales_of_prime_endpoints ha hz hsc hpnt hprime ?_
  have H := (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop (2*c)
  filter_upwards [H,eventually_gt_atTop (1 : ℝ)] with x hx hx'
  change 2*c ≤ Real.sqrt (Real.log x) at hx
  rw [inv_sqrt_eq_exp (zero_lt_one.trans hx'),unconditionalCAError,Real.exp_le_exp]
  have hu := Real.sqrt_nonneg (Real.log x)
  nlinarith only [Real.sq_sqrt (Real.log_nonneg hx'.le),mul_nonneg hu (sub_nonneg.mpr hx)]

theorem ca_rh_quantitative_log_scales_of_prime_endpoints {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z) (hsc : CAThresholdScales a z γ)
    (hpnt : PrimeCountingAsymptotic) (hprime : QuantitativePrimeEndpoints γ rhCAError) :
    CAQuantitativeLogScales a z γ rhCAError := by
  refine ca_quantitative_log_scales_of_prime_endpoints ha hz hsc hpnt hprime ?_
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 1,eventually_gt_atTop (1 : ℝ)] with x hx hx'
  rw [inv_sqrt_eq_exp (zero_lt_one.trans hx'),rhCAError,neg_div]
  exact le_mul_of_one_le_left (Real.exp_pos _).le (one_le_pow₀ hx)

end
end PaperIII
