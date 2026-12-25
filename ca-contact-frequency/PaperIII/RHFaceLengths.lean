import PaperIII.ThresholdErrors
import PaperIII.QuantitativeFaces

/-! The RH face-length part of Theorem 4. The only prime-counting error
used here is the ordinary RH bound for the logarithmic integral. -/
open CAFrequency FixedLevelFaithful Filter Set MeasureTheory
open scoped BigOperators Topology
namespace PaperIII
noncomputable section

/-- The RH prime-counting estimate with the logarithmic integral cut off
at 2. Changing the normalization of the integral adds a fixed constant. -/
def RHPrimeCountingError : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop,
    |(Nat.primeCounting ⌊x⌋₊ : ℝ)-(∫ t in (2 : ℝ)..x, (Real.log t)⁻¹)| ≤
      C*(Real.sqrt x*Real.log x)

private theorem logarithmic_integral_interval_bound {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    (∫ t in (2 : ℝ)..y, (Real.log t)⁻¹)-(∫ t in (2 : ℝ)..x, (Real.log t)⁻¹) ≤
      (y-x)/Real.log x := by
  have H (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) :
      IntervalIntegrable (fun t => (Real.log t)⁻¹) volume a b := by
    apply ContinuousOn.intervalIntegrable_of_Icc hab
    refine ContinuousOn.inv₀ (fun t ht => ?_) (fun t ht => ?_)
    · exact (Real.continuousAt_log (x := t) (by linarith only [ha,ht.1])).continuousWithinAt
    · exact (Real.log_pos (by linarith only [ha,ht.1])).ne'
  have hg : IntervalIntegrable (fun _ : ℝ => (Real.log x)⁻¹) volume x y :=
    intervalIntegrable_const
  have h := intervalIntegral.integral_mono_on hxy (H x y hx hxy) hg
    (by
      intro t ht
      exact inv_anti₀ (Real.log_pos (by linarith)) (Real.log_le_log (by linarith) ht.1))
  rw [intervalIntegral.integral_const,smul_eq_mul] at h
  have he := intervalIntegral.integral_add_adjacent_intervals (H 2 x le_rfl hx) (H x y hx hxy)
  rw [← he,add_sub_cancel_left,div_eq_mul_inv]
  exact h

theorem rh_prime_count_interval_bound (hp : RHPrimeCountingError) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop, ∀ y, x ≤ y → y ≤ 2*x →
      (Nat.primeCounting ⌊y⌋₊ : ℝ)-(Nat.primeCounting ⌊x⌋₊ : ℝ) ≤
        (y-x)/Real.log x+C*(Real.sqrt x*Real.log x) := by
  obtain ⟨C,hC,h⟩ := hp
  obtain ⟨T,hT⟩ := eventually_atTop.mp h
  refine ⟨5*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (2 : ℝ)] with x hx hx'
  intro y hxy hy
  have hL : Real.log y ≤ 2*Real.log x := by
    have H := Real.log_le_log (by linarith) hy
    rw [Real.log_mul (by norm_num) (by linarith)] at H
    linarith only [H,Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx']
  have hs : Real.sqrt y ≤ 2*Real.sqrt x := by
    have H : y ≤ 4*x := by linarith only [hy,hx']
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by norm_num at H ⊢; exact H)
  have hscale : Real.sqrt y*Real.log y ≤ 4*(Real.sqrt x*Real.log x) := by
    have H := mul_le_mul hs hL (Real.log_pos (by linarith)).le (by positivity)
    linarith only [H,show (2*Real.sqrt x)*(2*Real.log x)=4*(Real.sqrt x*Real.log x) by ring]
  have hsy := mul_le_mul_of_nonneg_left hscale hC
  linarith only [logarithmic_integral_interval_bound hx' hxy,(abs_le.mp (hT x hx)).1,
    (abs_le.mp (hT y (hx.trans hxy))).2,hsy]

theorem tendsto_arithmeticPower_envelope_decay_zero {a β : ℝ} (ha : 0 < a) (hβ : 0 < β)
    (hβ' : β < 1) (k : ℕ) :
    Tendsto (slopeEnvelopeDecay (arithmeticPower a β) k) atTop (𝓝 0) := by
  have H := ((tendsto_rpow_neg_atTop (sub_pos.mpr hβ')).const_mul (a*β)).add
    (tendsto_inv_atTop_zero.const_mul (β-(k : ℝ)))
  simp only [mul_zero,add_zero] at H
  refine H.congr' ?_
  filter_upwards [Real.tendsto_exp_atTop.eventually_gt_atTop start] with u hu
  rw [slopeEnvelopeDecay_arithmeticPower ha hβ k hu,div_eq_mul_inv,neg_sub]

theorem tendsto_arithmeticLogPower_envelope_decay_zero {a η : ℝ} (ha : 0 < a) (hη : 1 < η)
    (k : ℕ) :
    Tendsto (slopeEnvelopeDecay (arithmeticLogPower a η) k) atTop (𝓝 0) := by
  have H₁ : Tendsto (fun u : ℝ => (Real.log u)^(η-1)/u) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop (η-1) (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
  have H₂ := (((tendsto_inv_atTop_zero.const_mul (η-1)).comp Real.tendsto_log_atTop).sub
    (tendsto_const_nhds (x := (k : ℝ)))).mul tendsto_inv_atTop_zero
  have H := (H₁.const_mul (a*η)).add H₂
  simp only [mul_zero,add_zero] at H
  refine H.congr' ?_
  filter_upwards [Real.tendsto_exp_atTop.eventually_gt_atTop start] with u hu
  rw [slopeEnvelopeDecay_arithmeticLogPower ha (zero_lt_one.trans hη) k hu]
  simp only [Function.comp_apply,div_eq_mul_inv]
  ring

/-- The first/last-edge logarithmic span controls the length of a late
arithmetic face through the RH prime count and the sharp tie accounting. -/
theorem ca_arithmetic_RH_face_length {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ} {k B : ℕ} {f : ℝ → ℝ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hB : ClassicalCAMaxMultiplicityBound B)
    (hpnt : PrimeCountingAsymptotic) (hk : 0 < k)
    (hfamily : (∃ b β : ℝ, 0 < b ∧ 0 < β ∧ β < 1 ∧ f = arithmeticPower b β) ∨
      ∃ b η : ℝ, 0 < b ∧ 1 < η ∧ f = arithmeticLogPower b η)
    (hquant : CAQuantitativeLogScales a z γ rhCAError) (hcount : RHPrimeCountingError) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ l in atTop, ∀ v,
      AdjacentContacts (abscissa f a) (caY k a) l v →
        ((v-l : ℕ) : ℝ) ≤ C*(Real.sqrt (z l)*Real.log (z l))/slopeEnvelopeDecay f k (Real.log (z l)) := by
  obtain ⟨⟨C,hC,hspan⟩,hloc⟩ :=
    ca_arithmetic_face_locality ha hz hsc hk hfamily (Or.inr rfl) hquant
  obtain ⟨D,hD,hπ⟩ := rh_prime_count_interval_bound hcount
  obtain ⟨c,hc,T,hT,hV⟩ : ∃ c : ℝ, 0 < c ∧ ∃ T : ℝ, 7 ≤ T ∧ ∀ u ≥ T,
      c/u ≤ slopeEnvelopeDecay f k u ∧
      ∀ v ∈ Icc u (u+1), slopeEnvelopeDecay f k u/2 ≤ slopeEnvelopeDecay f k v := by
    rcases hfamily with ⟨b,β,hb,hβ,_,rfl⟩ | ⟨b,η,hb,hη,rfl⟩
    · exact arithmeticPower_decay_control hb hβ k
    · obtain ⟨c,hc,T,hT,h⟩ := arithmeticLogPower_decay_control hb hη k
      exact ⟨c,hc,T,(by norm_num : (7 : ℝ) ≤ 8).trans hT,h⟩
  have hdz : Tendsto (slopeEnvelopeDecay f k) atTop (𝓝 0) := by
    rcases hfamily with ⟨b,β,hb,hβ,hβ',rfl⟩ | ⟨b,η,hb,hη,rfl⟩
    · exact tendsto_arithmeticPower_envelope_decay_zero hb hβ hβ' k
    · exact tendsto_arithmeticLogPower_envelope_decay_zero hb hη k
  let F := ((a 0).primeFactors.card : ℝ)+2
  obtain ⟨K,hK⟩ := eventually_atTop.mp (ca_exceptional_edges_sharp_bound ha hz hB hsc hpnt)
  refine ⟨2*C+D+24*B+F,by dsimp [F]; positivity,?_⟩
  filter_upwards [hspan,hloc 1 zero_lt_one,
    (tendsto_threshold_atTop hz hsc).eventually hπ,
    (tendsto_threshold_atTop hz hsc).eventually_ge_atTop 2,
    eventually_ge_atTop K,(tendsto_logThreshold_atTop hsc).eventually_ge_atTop T,
    (tendsto_logThreshold_atTop hsc).eventually (hdz.eventually (Iio_mem_nhds zero_lt_one))]
    with l hl hl' hπ' hx0 hlK hlarge hdsmall
  intro v hv
  let r := v-1
  let x := z l
  let y := z r
  let u := Real.log x
  let d := slopeEnvelopeDecay f k u
  let Q := Real.sqrt x*u
  have hlr : l ≤ r := by have := hv.1; dsimp [r]; omega
  have hxy : x ≤ y := hz.1 hlr
  have hy : y ≤ 2*x := by
    have H := (div_le_iff₀ (by linarith : 0 < x)).mp (hl' v hv)
    change y ≤ (1+1)*x at H
    linarith only [H]
  have hu : 7 ≤ u := hT.trans hlarge
  have hu0 : 0 < u := by linarith
  have hd : 0 < d := (div_pos hc hu0).trans_le (hV u hlarge).1
  have hd₁ : d ≤ 1 := (show d < 1 from hdsmall).le
  have hQ : 1 ≤ Q := by
    have hs : 1 ≤ Real.sqrt x := (Real.le_sqrt zero_le_one (by linarith)).mpr (by linarith)
    exact one_le_mul_of_one_le_of_one_le hs (by linarith)
  have hcount' := hπ' y hxy hy
  have hwidth : y-x ≤ y*(Real.log y-u) := by
    have hxp : 0 < x := by linarith
    have hyp := hxp.trans_le hxy
    have H := Real.log_le_sub_one_of_pos (div_pos hxp hyp)
    rw [Real.log_div hxp.ne' hyp.ne'] at H
    rw [mul_comm y]
    apply (div_le_iff₀ hyp).mp
    rw [sub_div,div_self hyp.ne']
    linarith only [H]
  have hspan' : Real.log y-u ≤ C*(u^2*Real.exp (-u/2))/d := hl v hv
  have hspan0 : 0 ≤ Real.log y-u := sub_nonneg.mpr (Real.log_le_log (by linarith) hxy)
  have he : x*Real.exp (-u/2) = Real.sqrt x := by
    have hxp : 0 < x := by linarith
    have H : Real.exp (u/2) = Real.sqrt x := by rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hxp]; congr 1; ring
    rw [show -u/2 = -(u/2) by ring,Real.exp_neg,H]
    rw [← div_eq_mul_inv,div_eq_iff (Real.sqrt_pos.mpr hxp).ne',← pow_two,Real.sq_sqrt hxp.le]
  have hwidth' : (y-x)/u ≤ 2*C*Q/d := by
    calc
      _ ≤ (2*x*(C*(u^2*Real.exp (-u/2))/d))/u :=
        div_le_div_of_nonneg_right (hwidth.trans
          (mul_le_mul hy hspan' hspan0 (by positivity))) hu0.le
      _ = _ := by
        calc
          _ = 2*C*(x*Real.exp (-u/2))*u/d := by field_simp [hu0.ne',hd.ne']
          _ = _ := by rw [he]; unfold Q; ring
  have hLy := Real.log_le_log (by linarith : 0 < x) hxy
  have hs : Real.sqrt y ≤ 2*Real.sqrt x := by
    have H : y ≤ 4*x := by linarith only [hy,hx0]
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt (by norm_num at H ⊢; exact H)
  have hex : ((exceptionalCAEdges a r).card : ℝ) ≤ 24*B*Q := by
    have h := hK r (hlK.trans hlr)
    have hReal := div_le_div_of_nonneg_left (show 0 ≤ (12*(B : ℝ))*Real.sqrt y by positivity) hu0 hLy
    have hu₂ : 1 ≤ u*u := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    have hy' := mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ 12*(B : ℝ) by positivity)
    change ((exceptionalCAEdges a r).card : ℝ) ≤ 24*(B : ℝ)*(Real.sqrt x*u)
    refine h.trans (hReal.trans ?_)
    apply (div_le_iff₀ hu0).mpr
    have H := mul_le_mul_of_nonneg_left hu₂ (show 0 ≤ 24*(B : ℝ)*Real.sqrt x by positivity)
    nlinarith only [hy',H]
  obtain ⟨hr,_⟩ := ca_index_count_comparison ha hz r
  obtain ⟨_,hlower⟩ := ca_index_count_comparison ha hz l
  have hr' := (Nat.cast_le (α := ℝ)).mpr hr
  have hlower' := (Nat.cast_le (α := ℝ)).mpr hlower
  push_cast at hr' hlower'
  have hv' : (v : ℝ) = (r : ℝ)+1 := by exact_mod_cast (show v=r+1 by dsimp [r]; have := hv.1; omega)
  rw [Nat.cast_sub hv.1.le,hv']
  have hQ' : Q ≤ Q/d := (le_div_iff₀ hd).mpr (mul_le_of_le_one_right (zero_le_one.trans hQ) hd₁)
  have hF : F ≤ F*Q := le_mul_of_one_le_right (by dsimp [F]; positivity) hQ
  have H' := mul_le_mul_of_nonneg_left hQ' (show 0 ≤ D+24*(B : ℝ)+F by dsimp [F]; positivity)
  have H'' : (D+24*(B : ℝ)+F)*(Q/d)+2*C*Q/d =
      (2*C+D+24*(B : ℝ)+F)*Q/d := by ring
  change _ ≤ (2*C+D+24*(B : ℝ)+F)*Q/d
  linarith only [hcount',hwidth',hex,hr',hlower',hF,H',H'',
    show F = ((a 0).primeFactors.card : ℝ)+2 from rfl,
    show (D+24*(B : ℝ)+F)*Q = D*Q+24*B*Q+F*Q by ring]

end
end PaperIII
