import PaperIII.MarginEquivalent
import PaperIII.FaceCounts

/-! A smooth index profile for the mean-margin equivalent in §6.
The profile is the classical log threshold with a harmless fixed shift. -/
open CAFrequency Filter Set Asymptotics
open scoped BigOperators Topology
namespace PaperIII
noncomputable section

def smoothLogThreshold (x : ℝ) : ℝ := Real.log (x+8)+Real.log (Real.log (x+8))

private def smoothLogThresholdDeriv (x : ℝ) : ℝ :=
  (1+(Real.log (x+8))⁻¹)/(x+8)

private theorem smoothLogThreshold_hasDerivAt {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt smoothLogThreshold (smoothLogThresholdDeriv x) x := by
  have hn : 0 < x+8 := by positivity
  have hL : 0 < Real.log (x+8) := Real.log_pos (by linarith)
  have H := (Real.hasDerivAt_log hn.ne').comp x ((hasDerivAt_id x).add_const 8)
  have H' := H.add (H.log hL.ne')
  convert H' using 1
  · rfl
  · simp only [Function.comp_apply,id_eq,mul_one,smoothLogThresholdDeriv,div_eq_mul_inv]
    ring

private theorem smoothLogThreshold_tendsto_atTop : Tendsto smoothLogThreshold atTop atTop := by
  have H := Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 8 tendsto_id)
  exact H.atTop_add_atTop (Real.tendsto_log_atTop.comp H)

private theorem smoothLogThreshold_weighted_deriv {v : ℕ → ℝ}
    (hv : ∀ i : ℕ, (i : ℝ) ≤ v i ∧ v i ≤ (i : ℝ)+1) :
    Tendsto (fun i : ℕ => ((i : ℝ)+2)*smoothLogThresholdDeriv (v i)) atTop (𝓝 1) := by
  have hV : Tendsto v atTop atTop := tendsto_atTop_mono (fun i => (hv i).1) tendsto_natCast_atTop_atTop
  have hshift (d : ℝ) (hd : 0 ≤ d) :
      Tendsto (fun i : ℕ => ((i : ℝ)+2)/((i : ℝ)+d)) atTop (𝓝 1) := by
    have H := ((tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right _ d tendsto_natCast_atTop_atTop)).const_mul (2-d)).const_add (1 : ℝ)
    simp only [mul_zero,add_zero] at H
    refine H.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with i hi
    have hp : 0 < (i : ℝ)+d := add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr hi) hd
    change 1+(2-d)*((i : ℝ)+d)⁻¹ = _
    field_simp [hp.ne']
    ring
  have HR : Tendsto (fun i : ℕ => ((i : ℝ)+2)/(v i+8)) atTop (𝓝 1) := by
    refine (hshift 9 (by norm_num)).squeeze (hshift 8 (by norm_num)) ?_ ?_
    · intro i
      have hv0 : 0 < v i+8 := by linarith only [(hv i).1,Nat.cast_nonneg (α := ℝ) i]
      exact div_le_div_of_nonneg_left (by positivity) hv0 (by linarith only [(hv i).2])
    · intro i
      exact div_le_div_of_nonneg_left (by positivity) (show 0 < (i : ℝ)+8 by positivity)
        (by linarith only [(hv i).1])
  have HL := (tendsto_inv_atTop_zero.comp
    (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 8 hV))).const_add (1 : ℝ)
  rw [add_zero] at HL
  have H := HR.mul HL
  rw [mul_one] at H
  refine H.congr fun i => ?_
  simp only [smoothLogThresholdDeriv,Function.comp_apply]
  ring

private theorem smoothLogThreshold_between_near {v : ℕ → ℝ}
    (hv : ∀ i : ℕ, (i : ℝ) ≤ v i ∧ v i ≤ (i : ℝ)+1) :
    Tendsto (fun i => smoothLogThreshold (v i)-smoothLogThreshold (i : ℝ)) atTop (𝓝 0) := by
  have hV : Tendsto v atTop atTop := tendsto_atTop_mono (fun i => (hv i).1) tendsto_natCast_atTop_atTop
  have hN : Tendsto (fun i : ℕ => (i : ℝ)+8) atTop atTop :=
    tendsto_atTop_add_const_right _ 8 tendsto_natCast_atTop_atTop
  have hR : Tendsto (fun i => (v i+8)/((i : ℝ)+8)) atTop (𝓝 1) := by
    have H := (tendsto_inv_atTop_zero.comp hN).const_add (1 : ℝ)
    rw [add_zero] at H
    refine tendsto_const_nhds.squeeze H (fun i => ?_) (fun i => ?_)
    · exact (one_le_div (by positivity)).mpr (by linarith only [(hv i).1])
    · calc
        _ ≤ ((i : ℝ)+9)/((i : ℝ)+8) := div_le_div_of_nonneg_right
          (by linarith only [(hv i).2]) (by positivity)
        _ = _ := by
          change ((i : ℝ)+9)/((i : ℝ)+8) = 1+((i : ℝ)+8)⁻¹
          field_simp [show ((i : ℝ)+8) ≠ 0 by positivity]
          ring
  have hlog := Real.continuousAt_log one_ne_zero |>.tendsto.comp hR
  rw [Real.log_one] at hlog
  have H₁ : Tendsto (fun i => Real.log (v i+8)-Real.log ((i : ℝ)+8)) atTop (𝓝 0) := by
    refine hlog.congr fun i => ?_
    change Real.log ((v i+8)/((i : ℝ)+8)) = _
    rw [Real.log_div (by linarith only [(hv i).1,Nat.cast_nonneg (α := ℝ) i])
      (by positivity : ((i : ℝ)+8) ≠ 0)]
  have H₂ := (H₁.div_atTop (Real.tendsto_log_atTop.comp hN)).const_add 1
  rw [add_zero] at H₂
  have H₃ : Tendsto (fun i => Real.log (v i+8)/Real.log ((i : ℝ)+8)) atTop (𝓝 1) := by
    refine H₂.congr fun i => ?_
    change 1+(Real.log (v i+8)-Real.log ((i : ℝ)+8))/Real.log ((i : ℝ)+8) = _
    field_simp [(Real.log_pos (show 1 < (i : ℝ)+8 by linarith only [Nat.cast_nonneg (α := ℝ) i])).ne']
    ring
  have H₄ := Real.continuousAt_log one_ne_zero |>.tendsto.comp H₃
  rw [Real.log_one] at H₄
  have H₅ : Tendsto (fun i => Real.log (Real.log (v i+8))-Real.log (Real.log ((i : ℝ)+8))) atTop (𝓝 0) := by
    refine H₄.congr fun i => ?_
    change Real.log (Real.log (v i+8)/Real.log ((i : ℝ)+8)) = _
    rw [Real.log_div (Real.log_pos (by linarith only [(hv i).1,Nat.cast_nonneg (α := ℝ) i])).ne'
      (Real.log_pos (by linarith only [Nat.cast_nonneg (α := ℝ) i])).ne']
  have H := H₁.add H₅
  rw [add_zero] at H
  exact H.congr (fun i => by unfold smoothLogThreshold; ring)

private theorem logProfile_ratio_of_nearby {G g : ℝ → ℝ} {a b : ℕ → ℝ} {T : ℝ}
    (hp : ∀ u ≥ T, 0 < G u)
    (hD : ∀ u ≥ T, HasDerivAt (fun v => Real.log (G v)) (g u) u)
    (hg : Tendsto g atTop (𝓝 0)) (ha : Tendsto a atTop atTop)
    (hb : Tendsto b atTop atTop) (hn : Tendsto (fun i => b i-a i) atTop (𝓝 0)) :
    Tendsto (fun i => G (b i)/G (a i)) atTop (𝓝 1) := by
  obtain ⟨S,hS⟩ := eventually_atTop.mp (hg.eventually (Metric.ball_mem_nhds _ zero_lt_one))
  have H (u v : ℝ) (hu : max T S ≤ u) (hv : max T S ≤ v) (huv : u ≤ v) :
      |Real.log (G v)-Real.log (G u)| ≤ v-u := by
    rcases huv.eq_or_lt with rfl | huv
    · simp
    obtain ⟨w,hw,he⟩ := exists_deriv_eq_slope (fun t => Real.log (G t)) huv
      (fun t ht => (hD t ((le_max_left ..).trans (hu.trans ht.1))).continuousAt.continuousWithinAt)
      (fun t ht => (hD t ((le_max_left ..).trans (hu.trans ht.1.le))).differentiableAt.differentiableWithinAt)
    rw [(hD w ((le_max_left ..).trans (hu.trans hw.1.le))).deriv] at he
    have hh := hS w ((le_max_right ..).trans (hu.trans hw.1.le))
    rw [Real.dist_eq,sub_zero] at hh
    have hdiff := (eq_div_iff (sub_pos.mpr huv).ne').mp he
    rw [← hdiff,abs_mul,abs_of_nonneg (sub_nonneg.mpr huv.le)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hh.le (sub_nonneg.mpr huv.le)
  have Habs : Tendsto (fun i => |Real.log (G (b i))-Real.log (G (a i))|) atTop (𝓝 0) := by
    have hn' := hn.abs
    rw [abs_zero] at hn'
    refine tendsto_const_nhds.squeeze' hn' (Eventually.of_forall fun _ => abs_nonneg _) ?_
    filter_upwards [ha.eventually_ge_atTop (max T S),hb.eventually_ge_atTop (max T S)] with i hai hbi
    rcases le_total (a i) (b i) with h | h
    · exact (H _ _ hai hbi h).trans (le_abs_self _)
    · rw [abs_sub_comm (Real.log (G (b i))),abs_sub_comm (b i)]
      exact (H _ _ hbi hai h).trans (le_abs_self _)
  have Hlog : Tendsto (fun i => Real.log (G (b i))-Real.log (G (a i))) atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).mpr Habs
  have HE := Real.continuous_exp.continuousAt.tendsto.comp Hlog
  rw [Real.exp_zero] at HE
  refine HE.congr' ?_
  filter_upwards [ha.eventually_ge_atTop T,hb.eventually_ge_atTop T] with i hai hbi
  change Real.exp (Real.log (G (b i))-Real.log (G (a i))) = _
  rw [Real.exp_sub,Real.exp_log (hp _ hbi),Real.exp_log (hp _ hai)]


private theorem unit_interval_derivative_samples {F D : ℝ → ℝ}
    (hD : ∀ᶠ u in atTop, HasDerivAt F (D u) u) :
    ∃ ξ : ℕ → ℝ, (∀ i : ℕ, (i : ℝ) ≤ ξ i ∧ ξ i ≤ (i : ℝ)+1) ∧
      ∀ᶠ i : ℕ in atTop, F ((i : ℝ)+1)-F (i : ℝ) = D (ξ i) := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp hD
  have H (i : ℕ) : ∃ ξ : ℝ, (i : ℝ) ≤ ξ ∧ ξ ≤ (i : ℝ)+1 ∧
      (T ≤ (i : ℝ) → F ((i : ℝ)+1)-F (i : ℝ) = D ξ) := by
    by_cases h : T ≤ (i : ℝ)
    · obtain ⟨w,hw,he⟩ := exists_deriv_eq_slope F (by linarith : (i : ℝ) < i+1)
        (fun s hs => (hT s (h.trans hs.1)).continuousAt.continuousWithinAt)
        (fun s hs => (hT s (h.trans hs.1.le)).differentiableAt.differentiableWithinAt)
      rw [(hT w (h.trans hw.1.le)).deriv,show (i : ℝ)+1-i = 1 by ring,div_one] at he
      exact ⟨w,hw.1.le,hw.2.le,fun _ => he.symm⟩
    · exact ⟨i,le_rfl,by linarith,fun hi => (h hi).elim⟩
  choose ξ hl hr hh using H
  exact ⟨ξ,fun i => ⟨hl i,hr i⟩,
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop T).mono hh⟩

private theorem weighted_profile_drops {L d G g : ℝ → ℝ}
    {T : ℝ} (hL : ∀ u ≥ T, HasDerivAt L (-d u) u)
    (hp : ∀ u ≥ T, 0 < G u)
    (hD : ∀ u ≥ T, HasDerivAt (fun v => Real.log (G v)) (g u) u)
    (hg : Tendsto g atTop (𝓝 0)) (hr : Tendsto (fun u => d u/G u) atTop (𝓝 1)) :
    (fun i : ℕ => ((i : ℝ)+2)*(L (smoothLogThreshold i)-L (smoothLogThreshold ((i : ℝ)+1))))
      ~[atTop] fun i : ℕ => G (smoothLogThreshold i) := by
  let V := smoothLogThreshold
  have hcomp : ∀ᶠ t : ℝ in atTop,
      HasDerivAt (fun t => L (V t)) (-d (V t)*smoothLogThresholdDeriv t) t := by
    filter_upwards [eventually_ge_atTop (0 : ℝ),smoothLogThreshold_tendsto_atTop.eventually_ge_atTop T]
      with t ht ht'
    exact (hL _ ht').comp t (smoothLogThreshold_hasDerivAt ht)
  obtain ⟨ξ,hξ,he⟩ := unit_interval_derivative_samples hcomp
  have hξtop : Tendsto ξ atTop atTop := tendsto_atTop_mono (fun i => (hξ i).1) tendsto_natCast_atTop_atTop
  have hVtop := smoothLogThreshold_tendsto_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hVξ := smoothLogThreshold_tendsto_atTop.comp hξtop
  have H₁ := logProfile_ratio_of_nearby hp hD hg hVtop hVξ (smoothLogThreshold_between_near hξ)
  have H₂ := (hr.comp hVξ).mul (H₁.mul (smoothLogThreshold_weighted_deriv hξ))
  rw [mul_one,mul_one] at H₂
  have hn : ∀ᶠ i : ℕ in atTop, G (V i) ≠ 0 :=
    (hVtop.eventually_ge_atTop T).mono fun i hi => (hp _ hi).ne'
  apply (isEquivalent_iff_tendsto_one hn).mpr
  refine H₂.congr' ?_
  filter_upwards [he,hVξ.eventually_ge_atTop T] with i hi hT
  change d (V (ξ i))/G (V (ξ i))*(G (V (ξ i))/G (V i)*(((i : ℝ)+2)*smoothLogThresholdDeriv (ξ i))) =
    (((i : ℝ)+2)*(L (V i)-L (V ((i : ℝ)+1))))/G (V i)
  have hi' : L (V i)-L (V ((i : ℝ)+1)) = d (V (ξ i))*smoothLogThresholdDeriv (ξ i) := by
    change L (V ((i : ℝ)+1))-L (V i) = -d (V (ξ i))*smoothLogThresholdDeriv (ξ i) at hi
    linarith only [hi,show -d (V (ξ i))*smoothLogThresholdDeriv (ξ i) =
      -(d (V (ξ i))*smoothLogThresholdDeriv (ξ i)) by ring]
  rw [hi']
  have hh : d (V (ξ i))/G (V (ξ i))*G (V (ξ i)) = d (V (ξ i)) := div_mul_cancel₀ _ (hp _ hT).ne'
  calc
    _ = (d (V (ξ i))/G (V (ξ i))*G (V (ξ i)))*(((i : ℝ)+2)*smoothLogThresholdDeriv (ξ i))/G (V i) := by ring
    _ = _ := by rw [hh]; ring

private theorem smoothLogThreshold_div_natCast :
    Tendsto (fun i : ℕ => smoothLogThreshold i/(i : ℝ)) atTop (𝓝 0) := by
  have ht := tendsto_atTop_add_const_right atTop (8 : ℝ) tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun x : ℝ => Real.log x/x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hratio := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (8 : ℝ)
  rw [mul_zero] at hratio
  have H := (hlog.comp ht).mul (hratio.const_add 1)
  simp only [add_zero,mul_one] at H
  have H' : Tendsto (fun i : ℕ => Real.log ((i : ℝ)+8)/(i : ℝ)) atTop (𝓝 0) := by
    refine H.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with i hi
    change Real.log ((i : ℝ)+8)/((i : ℝ)+8)*(1+8*(i : ℝ)⁻¹) = _
    field_simp [((Nat.cast_pos (α := ℝ)).mpr hi).ne',show ((i : ℝ)+8) ≠ 0 by positivity]
  have HL := (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1
  have HS := H'.add H'
  rw [add_zero] at HS
  refine tendsto_const_nhds.squeeze' HS ?_ ?_
  · filter_upwards [HL] with i hi
    exact div_nonneg (add_nonneg (zero_le_one.trans hi) (Real.log_nonneg hi)) (Nat.cast_nonneg _)
  · filter_upwards [HL] with i hi
    change 1 ≤ Real.log ((i : ℝ)+8) at hi
    have H := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hi)
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by unfold smoothLogThreshold; linarith only [H]) (Nat.cast_nonneg _)


private theorem smoothLogThreshold_large (i : ℕ) : 1 < smoothLogThreshold i := by
  have H : 1 < Real.log ((i : ℝ)+8) := (Real.lt_log_iff_exp_lt (by positivity)).mpr
    (Real.exp_one_lt_three.trans (by linarith only [Nat.cast_nonneg (α := ℝ) i]))
  unfold smoothLogThreshold
  linarith only [H,Real.log_nonneg H.le]

private theorem weighted_model_sum {G g : ℝ → ℝ} (hp : ∀ u > 1, 0 < G u)
    (hD : ∀ u > 1, HasDerivAt (fun v => Real.log (G v)) (g u) u)
    (hg : Tendsto g atTop (𝓝 0)) {a T : ℝ} (ha : 0 < a) (hT : ∀ u ≥ T, a/u ≤ G u) :
    let q (i : ℕ) := G (smoothLogThreshold i)
    ((fun i => ∑ n ∈ Finset.range i, q n) ~[atTop] fun i : ℕ => (i : ℝ)*q i) ∧
      Tendsto (fun i : ℕ => (i : ℝ)*q i) atTop atTop := by
  let V := smoothLogThreshold
  let q (i : ℕ) := G (V i)
  let F (t : ℝ) := t*G (V t)
  let p (i : ℕ) := max (F ((i : ℝ)+1)-F (i : ℝ)) 0
  have hq (i : ℕ) : 0 < q i := hp _ (smoothLogThreshold_large i)
  have hVtop := smoothLogThreshold_tendsto_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hFtop : Tendsto (fun i : ℕ => (i : ℝ)*q i) atTop atTop := by
    have Hpos : Tendsto (fun i : ℕ => V i/(i : ℝ)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨smoothLogThreshold_div_natCast,?_⟩
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with i hi
      exact div_pos (zero_lt_one.trans (smoothLogThreshold_large i)) (Nat.cast_pos.mpr hi)
    refine tendsto_atTop_mono' atTop ?_ (Hpos.inv_tendsto_nhdsGT_zero.const_mul_atTop ha)
    filter_upwards [hVtop.eventually_ge_atTop T,eventually_ge_atTop (1 : ℕ)] with i hi hi'
    change a*(V i/(i : ℝ))⁻¹ ≤ _
    rw [inv_div]
    exact (by ring : a*((i : ℝ)/V i) = (i : ℝ)*(a/V i)).trans_le
      (mul_le_mul_of_nonneg_left (hT _ hi) (Nat.cast_nonneg _))
  have hFder : ∀ᶠ t : ℝ in atTop,
      HasDerivAt F (G (V t)*(1+t*smoothLogThresholdDeriv t*g (V t))) t := by
    filter_upwards [eventually_ge_atTop (0 : ℝ),smoothLogThreshold_tendsto_atTop.eventually_gt_atTop 1]
      with t ht ht'
    have hG : HasDerivAt G (G (V t)*g (V t)) (V t) := by
      have H := (hD _ ht').exp
      rw [Real.exp_log (hp _ ht')] at H
      refine H.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds ht'] with u hu
      exact (Real.exp_log (hp _ hu)).symm
    have H := (hasDerivAt_id t).mul (hG.comp t (smoothLogThreshold_hasDerivAt ht))
    convert H using 1
    · rfl
    · simp only [id_eq,one_mul,Function.comp_apply]
      ring
  obtain ⟨ξ,hξ,he⟩ := unit_interval_derivative_samples hFder
  have hξtop : Tendsto ξ atTop atTop := tendsto_atTop_mono (fun i => (hξ i).1) tendsto_natCast_atTop_atTop
  have hVξ := smoothLogThreshold_tendsto_atTop.comp hξtop
  have Hnear := logProfile_ratio_of_nearby (T := 2)
    (fun u hu => hp u ((by norm_num : (1 : ℝ) < 2).trans_le hu))
    (fun u hu => hD u ((by norm_num : (1 : ℝ) < 2).trans_le hu))
    hg hVtop hVξ (smoothLogThreshold_between_near hξ)
  have HS : Tendsto (fun t => t*smoothLogThresholdDeriv t) atTop (𝓝 1) := by
    have htop : Tendsto (fun t : ℝ => t+8) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
    have H := ((tendsto_inv_atTop_zero.comp htop).const_mul (8 : ℝ)).const_sub 1
    simp only [mul_zero,sub_zero] at H
    have H₁ := (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp htop)).const_add (1 : ℝ)
    rw [add_zero] at H₁
    have HH := H.mul H₁
    rw [mul_one] at HH
    refine HH.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    change (1-8*(t+8)⁻¹)*(1+(Real.log (t+8))⁻¹) = _
    unfold smoothLogThresholdDeriv
    field_simp [show t+8 ≠ 0 by positivity]
    ring
  have Hsmall := ((HS.comp hξtop).mul (hg.comp hVξ)).const_add (1 : ℝ)
  simp only [mul_zero,add_zero] at Hsmall
  have H := Hnear.mul Hsmall
  rw [mul_one] at H
  have Hdelta : (fun i : ℕ => F ((i : ℝ)+1)-F (i : ℝ)) ~[atTop] q := by
    rw [isEquivalent_iff_tendsto_one (Eventually.of_forall fun i => (hq i).ne')]
    refine H.congr' ?_
    filter_upwards [he] with i hi
    change G (V (ξ i))/q i*(1+ξ i*smoothLogThresholdDeriv (ξ i)*g (V (ξ i))) = _
    rw [Pi.div_apply,hi]
    ring
  have Hpos := Hdelta.eventually_pos (Eventually.of_forall hq)
  have Heq : p =ᶠ[atTop] fun i : ℕ => F ((i : ℝ)+1)-F (i : ℝ) :=
    Hpos.mono (fun i hi => max_eq_left hi.le)
  obtain ⟨J,hJ⟩ := eventually_atTop.mp Heq
  let C := (∑ i ∈ Finset.range J, p i)-F J
  have HsumEq : (fun N => ∑ i ∈ Finset.range N, p i) =ᶠ[atTop] (fun N => F N+C) := by
    filter_upwards [eventually_ge_atTop J] with N hN
    rw [← Finset.sum_range_add_sum_Ico _ hN]
    have H : (∑ i ∈ Finset.Ico J N, p i) =
        ∑ i ∈ Finset.Ico J N, (F ((i+1 : ℕ) : ℝ)-F (i : ℝ)) :=
      Finset.sum_congr rfl fun i hi => by rw [Nat.cast_succ]; exact hJ i (Finset.mem_Ico.mp hi).1
    rw [H,sum_Ico_slope_differences (fun i : ℕ => F (i : ℝ)) hN]
    unfold C
    ring
  have HsumTop : Tendsto (fun N => ∑ i ∈ Finset.range N, p i) atTop atTop :=
    (tendsto_atTop_add_const_right _ _ hFtop).congr' HsumEq.symm
  have HQ := sum_range_equivalent_of_equivalent (Hdelta.congr_left Heq.symm).symm
    (fun i => le_max_right ..) HsumTop
  have HF : (fun N : ℕ => F N+C) ~[atTop] fun N : ℕ => F N := by
    apply IsLittleO.isEquivalent
    refine ((isLittleO_const_left.mpr (Or.inr (tendsto_norm_atTop_atTop.comp hFtop)) :
      (fun _ : ℕ => C) =o[atTop] fun N : ℕ => F N)).congr (fun N => ?_) (fun _ => rfl)
    change C = F N+C-F N
    ring
  exact ⟨HQ.trans (HF.congr_left HsumEq.symm),hFtop⟩


private theorem log_difference_of_bounded_difference {a b : ℕ → ℝ} {e : ℝ}
    (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop)
    (h : Tendsto (fun i => a i-b i) atTop (𝓝 e)) :
    Tendsto (fun i => Real.log (a i)-Real.log (b i)) atTop (𝓝 0) := by
  have H := (h.div_atTop hb).const_add (1 : ℝ)
  rw [add_zero] at H
  have H' : Tendsto (fun i => a i/b i) atTop (𝓝 1) := by
    refine H.congr' ?_
    filter_upwards [hb.eventually_gt_atTop 0] with i hi
    change 1+(a i-b i)/b i = _
    field_simp [hi.ne']
    ring
  have Hlog := Real.continuousAt_log one_ne_zero |>.tendsto.comp H'
  rw [Real.log_one] at Hlog
  refine Hlog.congr' ?_
  filter_upwards [ha.eventually_gt_atTop 0,hb.eventually_gt_atTop 0] with i hai hbi
  change Real.log (a i/b i) = _
  rw [Real.log_div hai.ne' hbi.ne']

private theorem ca_threshold_smooth_index_error {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ}
    (hsc : CAThresholdScales a z γ) :
    Tendsto (fun i => Real.log (z i)-smoothLogThreshold (i : ℝ)) atTop (𝓝 0) := by
  let L (n : ℕ) := (n : ℝ)+8
  let V (n : ℕ) := (n : ℝ)+2
  have hL : Tendsto L atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hV : Tendsto V atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have H : Tendsto (fun n => L n-V n) atTop (𝓝 6) := tendsto_const_nhds.congr (by intro n; dsimp [L,V]; ring)
  have H₁ := log_difference_of_bounded_difference hL hV H
  have H₂ := log_difference_of_bounded_difference (Real.tendsto_log_atTop.comp hL)
    (Real.tendsto_log_atTop.comp hV) H₁
  have H := hsc.threshold.sub (H₁.add H₂)
  rw [add_zero,sub_zero] at H
  exact H.congr (fun i => by dsimp [L,V,caIndexLog,smoothLogThreshold,Function.comp_def]; ring)

private theorem calibrated_profile_displacement {L d G g : ℝ → ℝ} {T : ℝ}
    {a b : ℕ → ℝ} (hL : ∀ u ≥ T, HasDerivAt L (-d u) u)
    (hp : ∀ u > 1, 0 < G u)
    (hD : ∀ u > 1, HasDerivAt (fun v => Real.log (G v)) (g u) u)
    (hg : Tendsto g atTop (𝓝 0)) (hr : Tendsto (fun u => d u/G u) atTop (𝓝 1))
    (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop)
    (hn : Tendsto (fun i => a i-b i) atTop (𝓝 0)) :
    (fun i => L (a i)-L (b i)) =o[atTop] fun i => G (b i) := by
  classical
  have hex (i : ℕ) : ∃ t, min (a i) (b i) ≤ t ∧ t ≤ max (a i) (b i) ∧
      (T ≤ a i → T ≤ b i → L (a i)-L (b i) = -d t*(a i-b i)) := by
    by_cases h : T ≤ a i ∧ T ≤ b i
    · have hM (u v : ℝ) (hu : T ≤ u) (huv : u < v) :
          ∃ t ∈ Ioo u v, L v-L u = -d t*(v-u) := by
        obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope L huv
          (fun s hs => (hL s (hu.trans hs.1)).continuousAt.continuousWithinAt)
          (fun s hs => (hL s (hu.trans hs.1.le)).differentiableAt.differentiableWithinAt)
        rw [(hL t (hu.trans ht.1.le)).deriv] at he
        exact ⟨t,ht,((eq_div_iff (sub_pos.mpr huv).ne').mp he).symm⟩
      rcases lt_trichotomy (a i) (b i) with hlt | he | hlt
      · obtain ⟨t,ht,he⟩ := hM _ _ h.1 hlt
        exact ⟨t,(min_le_left ..).trans ht.1.le,ht.2.le.trans (le_max_right ..),
          fun _ _ => by linarith only [he,show -d t*(a i-b i) = -(-d t*(b i-a i)) by ring]⟩
      · exact ⟨a i,min_le_left ..,le_max_left ..,fun _ _ => by simp [he]⟩
      · obtain ⟨t,ht,he⟩ := hM _ _ h.2 hlt
        exact ⟨t,(min_le_right ..).trans ht.1.le,ht.2.le.trans (le_max_left ..),fun _ _ => he⟩
    · exact ⟨a i,min_le_left ..,le_max_left ..,fun h₁ h₂ => (h ⟨h₁,h₂⟩).elim⟩
  choose t hl hu he using hex
  have ht : Tendsto t atTop atTop := by
    refine tendsto_atTop.2 fun u => ?_
    filter_upwards [ha.eventually_ge_atTop u,hb.eventually_ge_atTop u] with i hai hbi
    exact (le_min hai hbi).trans (hl i)
  have htnear : Tendsto (fun i => t i-b i) atTop (𝓝 0) := by
    have H := hn.abs
    rw [abs_zero] at H
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine tendsto_const_nhds.squeeze H (fun _ => abs_nonneg _) (fun i => ?_)
    change |t i-b i| ≤ |a i-b i|
    rcases le_total (a i) (b i) with hh | hh
    · have HL := hl i
      have HU := hu i
      rw [min_eq_left hh] at HL
      rw [max_eq_right hh] at HU
      rw [abs_of_nonpos (sub_nonpos.mpr HU),abs_of_nonpos (sub_nonpos.mpr hh)]
      linarith only [HL]
    · have HL := hl i
      have HU := hu i
      rw [min_eq_right hh] at HL
      rw [max_eq_left hh] at HU
      rw [abs_of_nonneg (sub_nonneg.mpr HL),abs_of_nonneg (sub_nonneg.mpr hh)]
      linarith only [HU]
  have Hr := logProfile_ratio_of_nearby (T := 2)
    (fun u hu => hp u ((by norm_num : (1 : ℝ) < 2).trans_le hu))
    (fun u hu => hD u ((by norm_num : (1 : ℝ) < 2).trans_le hu)) hg hb ht htnear
  have H := (((hr.comp ht).mul Hr).neg).mul hn
  simp only [mul_one,mul_zero] at H
  refine (isLittleO_iff_tendsto' ((hb.eventually_gt_atTop 1).mono fun i hi e => ((hp _ hi).ne' e).elim)).mpr ?_
  refine H.congr' ?_
  filter_upwards [ha.eventually_ge_atTop T,hb.eventually_ge_atTop T,ht.eventually_gt_atTop 1] with i hai hbi hti
  rw [he i hai hbi]
  change -(d (t i)/G (t i)*(G (t i)/G (b i)))*(a i-b i) = _
  field_simp [(hp _ hti).ne']

/-- Smooth sampled slopes and a vanishing relative fitted error imply
the arithmetic margin equivalent. The analytical inputs are derivative
comparisons on the ordinary log-threshold scale. -/
theorem ca_mean_margin_equivalent_of_envelope {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ}
    {x y : ℕ → ℝ} (hx : StrictMono x) (hy : StrictMono y)
    (hsc : CAThresholdScales a z γ) {c : ℕ → ℕ} (hc : StrictMono c) (h0 : c 0 = 0)
    (hface : ∀ j, AdjacentContacts x y (c j) (c (j+1))) {L d G g : ℝ → ℝ}
    {T b : ℝ} (hb : 0 < b) (hLower : ∀ u ≥ T, b/u ≤ G u)
    (hL : ∀ u ≥ T, HasDerivAt L (-d u) u)
    (hG : ∀ u > 1, 0 < G u)
    (hD : ∀ u > 1, HasDerivAt (fun v => Real.log (G v)) (g u) u)
    (hg : Tendsto g atTop (𝓝 0)) (hr : Tendsto (fun u => d u/G u) atTop (𝓝 1))
    (hfit : (fun i => Real.log (fittedSlope x y c hc h0 i)-L (Real.log (z i))) =o[atTop]
      fun i => d (Real.log (z i))) :
    (fun N => prefixMean (margin x y) (N+1)) ~[atTop] fun N => d (Real.log (z (N-1))) := by
  let V (i : ℕ) := smoothLogThreshold (i : ℝ)
  let U (i : ℕ) := Real.log (z i)
  let q (i : ℕ) := G (V i)
  have hq (i : ℕ) : 0 < q i := hG _ (smoothLogThreshold_large i)
  have hVtop := smoothLogThreshold_tendsto_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hUtop := tendsto_logThreshold_atTop hsc
  have hnear := ca_threshold_smooth_index_error hsc
  have equivalentToModel {u : ℕ → ℝ} (hutop : Tendsto u atTop atTop)
      (hunear : Tendsto (fun i => u i-V i) atTop (𝓝 0)) :
      (fun i => d (u i)) ~[atTop] q := by
    have Hnear := logProfile_ratio_of_nearby (T := 2)
      (fun u hu => hG u ((by norm_num : (1 : ℝ) < 2).trans_le hu))
      (fun u hu => hD u ((by norm_num : (1 : ℝ) < 2).trans_le hu))
      hg hVtop hutop hunear
    rw [isEquivalent_iff_tendsto_one (Eventually.of_forall fun i => (hq i).ne')]
    have H := (hr.comp hutop).mul Hnear
    rw [mul_one] at H
    refine H.congr' ?_
    filter_upwards [hutop.eventually_gt_atTop 1] with i hi
    change d (u i)/G (u i)*(G (u i)/q i) = _
    rw [Pi.div_apply,← mul_div_assoc,div_mul_cancel₀ _ (hG _ hi).ne']
  have HE := equivalentToModel hUtop hnear
  have hrel := hfit.trans_isBigO HE.isBigO
  have hdsp := calibrated_profile_displacement hL hG hD hg hr hUtop hVtop hnear
  have herror : (fun i => Real.log (fittedSlope x y c hc h0 i)-L (V i)) =o[atTop] q := by
    refine (hrel.add hdsp).congr (fun i => ?_) (fun _ => rfl)
    change (Real.log (fittedSlope x y c hc h0 i)-L (U i))+(L (U i)-L (V i)) = _
    ring
  obtain ⟨hqsum,hqtop⟩ := weighted_model_sum hG hD hg hb hLower
  have hT (u : ℝ) (hu : max T 2 ≤ u) : 1 < u :=
    (by norm_num : (1 : ℝ) < 2).trans_le ((le_max_right ..).trans hu)
  have Hprofile := weighted_profile_drops (T := max T 2)
    (fun u hu => hL u ((le_max_left ..).trans hu))
    (fun u hu => hG u (hT u hu)) (fun u hu => hD u (hT u hu)) hg hr
  have HP : (fun i : ℕ => ((i : ℝ)+2)*(L (V i)-L (V (i+1)))) ~[atTop] q := by
    simpa only [V,q,Nat.cast_succ] using Hprofile
  have H := sum_margin_equivalent_of_sampled_profile hx hy hc h0 hface hq HP hqsum hqtop herror
  have H' := H.div (IsEquivalent.refl (u := fun N : ℕ => ((N+1 : ℕ) : ℝ)))
  have H'' : (fun N : ℕ => ((N : ℝ)*q N)/((N+1 : ℕ) : ℝ)) ~[atTop] q := by
    rw [isEquivalent_iff_tendsto_one (Eventually.of_forall fun i => (hq i).ne')]
    have H := (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_add_const_right atTop (1 : ℝ) (tendsto_natCast_atTop_atTop (R := ℝ)))).const_sub (1 : ℝ)
    rw [sub_zero] at H
    refine H.congr fun N => ?_
    change 1-((N : ℝ)+1)⁻¹ = ((N : ℝ)*q N)/((N+1 : ℕ) : ℝ)/q N
    rw [Nat.cast_succ]
    field_simp [show ((N : ℝ)+1) ≠ 0 by positivity,(hq N).ne']
    ring
  have Hstep : Tendsto (fun i => U i-U (i-1)) atTop (𝓝 0) := by
    refine ((tendsto_logThreshold_succ_sub hsc).comp (tendsto_sub_atTop_nat 1)).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with i hi
    change U (i-1+1)-U (i-1) = _
    rw [Nat.sub_add_cancel hi]
  have Hprev : (fun i => d (U (i-1))) ~[atTop] q := by
    refine equivalentToModel (hUtop.comp (tendsto_sub_atTop_nat 1)) ?_
    have H := hnear.sub Hstep
    rw [sub_zero] at H
    exact H.congr (fun i => by change U i-V i-(U i-U (i-1)) = U (i-1)-V i; ring)
  apply (H'.trans (H''.trans Hprev.symm)).congr_left
  exact Eventually.of_forall fun N => by simp only [Pi.div_apply,prefixMean,div_eq_mul_inv,mul_comm]


def arithmeticPowerLeadingDecay (b β u : ℝ) : ℝ := b*β*u^(β-1)
def arithmeticLogPowerLeadingDecay (b η u : ℝ) : ℝ := b*η*(Real.log u)^(η-1)/u

private theorem log_power_leading_deriv {b β u : ℝ} (hb : 0 < b) (hβ : 0 < β) (hu : 1 < u) :
    HasDerivAt (fun v => Real.log (arithmeticPowerLeadingDecay b β v)) ((β-1)/u) u := by
  have H := ((Real.hasDerivAt_log (zero_lt_one.trans hu).ne').const_mul (β-1)).const_add (Real.log (b*β))
  have H' : HasDerivAt (fun u => (β-1)*Real.log u+Real.log (b*β)) ((β-1)/u) u := by
    simpa only [div_eq_mul_inv,add_comm] using H
  refine H'.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hu] with v hv
  have hv0 := zero_lt_one.trans (show 1 < v from hv)
  rw [arithmeticPowerLeadingDecay,Real.log_mul (mul_pos hb hβ).ne'
    (Real.rpow_pos_of_pos hv0 _).ne',Real.log_rpow hv0]
  ring

private theorem log_logPower_leading_deriv {b η u : ℝ} (hb : 0 < b) (hη : 1 < η) (hu : 1 < u) :
    HasDerivAt (fun v => Real.log (arithmeticLogPowerLeadingDecay b η v))
      (((η-1)/(Real.log u)-1)/u) u := by
  have hu0 := zero_lt_one.trans hu
  have H := Real.hasDerivAt_log hu0.ne'
  have H' := (((Real.hasDerivAt_log (Real.log_pos hu).ne').comp u H).const_mul (η-1)).const_add
    (Real.log (b*η))
  have H'' : HasDerivAt (fun v => (η-1)*Real.log (Real.log v)+Real.log (b*η)-Real.log v)
      (((η-1)/(Real.log u)-1)/u) u := by
    convert H'.sub H using 1
    · ext v
      simp only [Pi.sub_apply,Function.comp_apply,add_comm]
    · simp only [div_eq_mul_inv]
      ring
  refine H''.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hu] with v hv
  have hv0 := zero_lt_one.trans (show 1 < v from hv)
  have hvL := Real.log_pos (show 1 < v from hv)
  rw [arithmeticLogPowerLeadingDecay,Real.log_div
    (mul_pos (mul_pos hb (zero_lt_one.trans hη)) (Real.rpow_pos_of_pos hvL _)).ne' hv0.ne',
    Real.log_mul (mul_pos hb (zero_lt_one.trans hη)).ne' (Real.rpow_pos_of_pos hvL _).ne',
    Real.log_rpow hvL]
  ring

private theorem power_leading_equivalent {b β : ℝ} (hb : 0 < b) (hβ : 0 < β) (k : ℕ) :
    Tendsto (fun u => slopeEnvelopeDecay (arithmeticPower b β) k u/arithmeticPowerLeadingDecay b β u)
      atTop (𝓝 1) := by
  refine (arithmeticPower_decay_ratio hb hβ k).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  rw [arithmeticPowerLeadingDecay,Real.rpow_sub_one hu.ne',← mul_div_assoc]

private theorem arithmetic_envelope_antitone {f : ℝ → ℝ} {γ : ℝ} {k : ℕ} (hf : Regular f)
    (hd : ∀ᶠ u in atTop, 0 ≤ slopeEnvelopeDecay f k u) :
    ∀ᶠ u in atTop, ∀ v ≥ u, logSlopeEnvelope f k γ v ≤ logSlopeEnvelope f k γ u := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hd.and
    ((eventually_gt_atTop (0 : ℝ)).and (Real.tendsto_exp_atTop.eventually_gt_atTop start)))
  have H : AntitoneOn (logSlopeEnvelope f k γ) (Ici T) := by
    have HD (u : ℝ) (hu : T ≤ u) := logSlopeEnvelope_hasDerivAt hf k γ (hT u hu).2.1 (hT u hu).2.2
    apply antitoneOn_of_deriv_nonpos (convex_Ici T)
      (fun u hu => (HD u hu).continuousAt.continuousWithinAt)
      (fun u hu => (HD u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    rw [interior_Ici]
    intro u hu
    have hu' : T ≤ u := (show T < u from hu).le
    rw [(HD u hu').deriv]
    exact neg_nonpos.mpr (hT u hu').1
  filter_upwards [eventually_ge_atTop T] with u hu
  exact fun v huv => H hu (hu.trans huv) huv

private theorem ca_arithmetic_fitted_relative {a : ℕ → ℕ} {z : ℕ → ℝ} {γ c₀ : ℝ}
    {k : ℕ} {f : ℝ → ℝ} (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hk : 0 < k) (hc₀ : 0 < c₀)
    (hfamily : (∃ b β : ℝ, 0 < b ∧ 0 < β ∧ β < 1 ∧ f = arithmeticPower b β) ∨
      ∃ b η : ℝ, 0 < b ∧ 1 < η ∧ f = arithmeticLogPower b η)
    (hquant : CAQuantitativeLogScales a z γ (unconditionalCAError c₀))
    {c : ℕ → ℕ} (hc : StrictMono c) (h0 : c 0 = 0)
    (hface : ∀ j, AdjacentContacts (abscissa f a) (caY k a) (c j) (c (j+1))) :
    (fun i => Real.log (fittedSlope (abscissa f a) (caY k a) c hc h0 i) -
      logSlopeEnvelope f k γ (Real.log (z i))) =o[atTop]
      fun i => slopeEnvelopeDecay f k (Real.log (z i)) := by
  have ⟨hf,hcurv,hdecay⟩ : Regular f ∧ Tendsto (curvature f) atTop (𝓝 1) ∧
      (∃ b : ℝ, 0 < b ∧ ∃ T : ℝ, 7 ≤ T ∧ ∀ u ≥ T,
        b/u ≤ slopeEnvelopeDecay f k u ∧
        ∀ v ∈ Icc u (u+1), slopeEnvelopeDecay f k u/2 ≤ slopeEnvelopeDecay f k v) := by
    rcases hfamily with ⟨b,β,hb,hβ,hβ',rfl⟩ | ⟨b,η,hb,hη,rfl⟩
    · exact ⟨arithmeticPower_regular hb hβ,tendsto_curvature_arithmeticPower hb hβ hβ',
        arithmeticPower_decay_control hb hβ k⟩
    · obtain ⟨b',hb',T,hT,h⟩ := arithmeticLogPower_decay_control hb hη k
      exact ⟨arithmeticLogPower_regular hb (zero_lt_one.trans hη),tendsto_curvature_arithmeticLogPower hb hη,
        ⟨b',hb',T,(by norm_num : (7 : ℝ) ≤ 8).trans hT,h⟩⟩
  have hdpos : ∀ᶠ u in atTop, 0 ≤ slopeEnvelopeDecay f k u := by
    obtain ⟨b,hb,T,hT,h⟩ := hdecay
    filter_upwards [eventually_ge_atTop T] with u hu
    exact (div_pos hb ((by norm_num : (0 : ℝ) < 7).trans_le (hT.trans hu))).le.trans (h u hu).1
  let U (i : ℕ) := Real.log (z i)
  have hpos (i : ℕ) : 0 < z i := zero_lt_one.trans (hz.2.1 i)
  have ⟨_,hlocal⟩ := ca_arithmetic_face_locality ha hz hsc hk hfamily
    (Or.inl ⟨c₀,hc₀,rfl⟩) hquant
  have hlocal' : ∀ᶠ l in atTop, ∀ v, AdjacentContacts (abscissa f a) (caY k a) l v →
      U (v-1) ≤ U l+1 := by
    have H := hlocal (Real.exp 1-1) (sub_pos.mpr (Real.one_lt_exp_iff.mpr zero_lt_one))
    filter_upwards [H] with l hl
    intro v hv
    have h := hl v hv
    rw [add_sub_cancel] at h
    have H := Real.log_le_log (div_pos (hpos _) (hpos _)) h
    rw [Real.log_div (hpos _).ne' (hpos _).ne',Real.log_exp] at H
    exact show U (v-1) ≤ U l+1 by linarith only [H]
  exact fitted_envelope_relative_error (abscissa_strict ha hf) (caY_strictMono ha hk)
    (fun i j h => Real.log_le_log (hpos i) (hz.1 h)) (tendsto_logThreshold_atTop hsc) hc h0 hface
    (arithmetic_envelope_antitone hf hdpos) (unconditionalCAError_antitoneOn hc₀)
    (tendsto_mul_unconditionalCAError hc₀) hdecay
    (ca_log_slope_quantitative_unconditional ha hz hsc hk hf hcurv hc₀ hquant) hlocal'

private theorem ca_arithmetic_mean_margin_equivalent_succ {a : ℕ → ℕ} {z : ℕ → ℝ} {γ c₀ : ℝ} {k : ℕ}
    {f : ℝ → ℝ} (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hk : 0 < k) (hc₀ : 0 < c₀)
    (hfamily : (∃ b β : ℝ, 0 < b ∧ 0 < β ∧ β < 1 ∧ f = arithmeticPower b β) ∨
      ∃ b η : ℝ, 0 < b ∧ 1 < η ∧ f = arithmeticLogPower b η)
    (hquant : CAQuantitativeLogScales a z γ (unconditionalCAError c₀)) :
    (fun N => prefixMean (margin (abscissa f a) (caY k a)) (N+1)) ~[atTop]
      fun N => slopeEnvelopeDecay f k (Real.log (z (N-1))) := by
  have ⟨hf,hcof⟩ : Regular f ∧
      ∀ N, ∃ i > N, contact (abscissa f a) (caY k a) i := by
    rcases hfamily with ⟨b,β,hb,hβ,hβ',rfl⟩ | ⟨b,η,hb,hη,rfl⟩
    · exact ⟨arithmeticPower_regular hb hβ,
        (ca_arithmetic_families_cofinal ha hsc hk hb hβ hβ' (show (1 : ℝ) < 2 by norm_num)).1⟩
    · exact ⟨arithmeticLogPower_regular hb (zero_lt_one.trans hη),
        (ca_arithmetic_families_cofinal ha hsc hk hb (by norm_num : (0 : ℝ) < 1/2)
          (by norm_num) hη).2⟩
  obtain ⟨c,hc,h0,hface,_⟩ := exists_complete_face_enumeration (abscissa_strict ha hf)
    (caY_strictMono ha hk) hcof
  have hfit := ca_arithmetic_fitted_relative ha hz hsc hk hc₀ hfamily hquant hc h0 hface
  let T := max (Real.log start+1) (Real.exp 1)
  have hL (u : ℝ) (hu : T ≤ u) :
      HasDerivAt (logSlopeEnvelope f k γ) (-slopeEnvelopeDecay f k u) u := by
    have hu1 : 0 < u := (Real.exp_pos 1).trans_le ((le_max_right ..).trans hu)
    have h : Real.log start < u := (by linarith : Real.log start < Real.log start+1).trans_le
      ((le_max_left ..).trans hu)
    exact logSlopeEnvelope_hasDerivAt hf k γ hu1 ((Real.log_lt_iff_lt_exp start_pos).mp h)
  rcases hfamily with ⟨b,β,hb,hβ,hβ',rfl⟩ | ⟨b,η,hb,hη,rfl⟩
  · have Hlower (u : ℝ) (hu : T ≤ u) : b*β/u ≤ arithmeticPowerLeadingDecay b β u := by
      have hu1 : 1 ≤ u := (le_of_lt (Real.one_lt_exp_iff.mpr zero_lt_one)).trans
        ((le_max_right ..).trans hu)
      have hu0 := zero_lt_one.trans_le hu1
      rw [arithmeticPowerLeadingDecay,Real.rpow_sub_one hu0.ne',← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (by simpa using mul_le_mul_of_nonneg_left (Real.one_le_rpow hu1 hβ.le) (by positivity : 0 ≤ b*β))
        hu0.le
    have Hd : Tendsto (fun u : ℝ => (β-1)/u) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv,mul_zero] using
        (tendsto_inv_atTop_zero.const_mul (β-1))
    exact ca_mean_margin_equivalent_of_envelope (abscissa_strict ha hf) (caY_strictMono ha hk)
      hsc hc h0 hface (mul_pos hb hβ) Hlower hL
      (fun u hu => mul_pos (mul_pos hb hβ) (Real.rpow_pos_of_pos (zero_lt_one.trans hu) _))
      (fun _ => log_power_leading_deriv hb hβ)
      Hd
      (power_leading_equivalent hb hβ k) hfit
  · have hη0 := zero_lt_one.trans hη
    have Hlower (u : ℝ) (hu : T ≤ u) : b*η/u ≤ arithmeticLogPowerLeadingDecay b η u := by
      have hu0 := (Real.exp_pos 1).trans_le ((le_max_right ..).trans hu)
      have hlog : 1 ≤ Real.log u := (Real.le_log_iff_exp_le hu0).mpr ((le_max_right ..).trans hu)
      have H := mul_le_mul_of_nonneg_left (Real.one_le_rpow hlog (sub_nonneg.mpr hη.le))
        (mul_nonneg hb.le hη0.le)
      exact div_le_div_of_nonneg_right (by simpa only [mul_one] using H) hu0.le
    have Hd : Tendsto (fun u : ℝ => (((η-1)/(Real.log u)-1)/u)) atTop (𝓝 0) := by
      have H := ((tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul (η-1)).sub
        (tendsto_const_nhds (x := (1 : ℝ)))
      exact (H.div_atTop tendsto_id).congr (by intro u; simp only [Function.comp_apply,id_eq,div_eq_mul_inv])
    exact ca_mean_margin_equivalent_of_envelope (abscissa_strict ha hf) (caY_strictMono ha hk)
      hsc hc h0 hface (mul_pos hb hη0) Hlower hL
      (fun u hu => div_pos (mul_pos (mul_pos hb hη0) (Real.rpow_pos_of_pos (Real.log_pos hu) _))
        (zero_lt_one.trans hu))
      (fun _ => log_logPower_leading_deriv hb hη) Hd (arithmeticLogPower_decay_ratio hb hη k) hfit


/-- Equation (3) for the two arithmetic families. The prefix of length `N` ends at
state `N-1` and its last incoming edge has threshold `z (N-2)`. -/
theorem ca_arithmetic_mean_margin_equivalent {a : ℕ → ℕ} {z : ℕ → ℝ} {γ c₀ : ℝ} {k : ℕ}
    {f : ℝ → ℝ} (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hk : 0 < k) (hc₀ : 0 < c₀)
    (hfamily : (∃ b β : ℝ, 0 < b ∧ 0 < β ∧ β < 1 ∧ f = arithmeticPower b β) ∨
      ∃ b η : ℝ, 0 < b ∧ 1 < η ∧ f = arithmeticLogPower b η)
    (hquant : CAQuantitativeLogScales a z γ (unconditionalCAError c₀)) :
    (fun N => prefixMean (margin (abscissa f a) (caY k a)) N) ~[atTop]
      fun N => slopeEnvelopeDecay f k (Real.log (z (N-2))) := by
  have H := (ca_arithmetic_mean_margin_equivalent_succ ha hz hsc hk hc₀ hfamily hquant).comp_tendsto
    (tendsto_sub_atTop_nat 1)
  apply (H.congr_right ?_).congr_left
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    change prefixMean (margin (abscissa f a) (caY k a)) (N-1+1) = _
    rw [Nat.sub_add_cancel hN]
  · exact Eventually.of_forall fun N => by simp only [Function.comp_apply,Nat.sub_sub,one_add_one_eq_two]

/-- The explicit leading equivalent in Theorem 4 for the power family. -/
theorem ca_arithmeticPower_mean_margin {a : ℕ → ℕ} {z : ℕ → ℝ} {γ c₀ b β : ℝ} {k : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hk : 0 < k) (hc₀ : 0 < c₀)
    (hb : 0 < b) (hβ : 0 < β) (hβ' : β < 1)
    (hquant : CAQuantitativeLogScales a z γ (unconditionalCAError c₀)) :
    (fun N => prefixMean (margin (abscissa (arithmeticPower b β) a) (caY k a)) N) ~[atTop]
      fun N => arithmeticPowerLeadingDecay b β (Real.log (z (N-2))) := by
  have H := ca_arithmetic_mean_margin_equivalent ha hz hsc hk hc₀
    (Or.inl ⟨b,β,hb,hβ,hβ',rfl⟩) hquant
  refine H.trans ((isEquivalent_iff_tendsto_one ?_).mpr ?_)
  · filter_upwards [((tendsto_logThreshold_atTop hsc).comp (tendsto_sub_atTop_nat 2)).eventually_gt_atTop 0]
      with N hN
    exact (mul_pos (mul_pos hb hβ) (Real.rpow_pos_of_pos hN _)).ne'
  · exact (power_leading_equivalent hb hβ k).comp
      ((tendsto_logThreshold_atTop hsc).comp (tendsto_sub_atTop_nat 2))

/-- The explicit leading equivalent in Theorem 4 for the log-power family. -/
theorem ca_arithmeticLogPower_mean_margin {a : ℕ → ℕ} {z : ℕ → ℝ} {γ c₀ b η : ℝ} {k : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hk : 0 < k) (hc₀ : 0 < c₀)
    (hb : 0 < b) (hη : 1 < η)
    (hquant : CAQuantitativeLogScales a z γ (unconditionalCAError c₀)) :
    (fun N => prefixMean (margin (abscissa (arithmeticLogPower b η) a) (caY k a)) N) ~[atTop]
      fun N => arithmeticLogPowerLeadingDecay b η (Real.log (z (N-2))) := by
  have H := ca_arithmetic_mean_margin_equivalent ha hz hsc hk hc₀
    (Or.inr ⟨b,η,hb,hη,rfl⟩) hquant
  refine H.trans ((isEquivalent_iff_tendsto_one ?_).mpr ?_)
  · filter_upwards [((tendsto_logThreshold_atTop hsc).comp (tendsto_sub_atTop_nat 2)).eventually_gt_atTop 1]
      with N hN
    exact (div_pos (mul_pos (mul_pos hb (zero_lt_one.trans hη)) (Real.rpow_pos_of_pos (Real.log_pos hN) _))
      (zero_lt_one.trans hN)).ne'
  · exact (arithmeticLogPower_decay_ratio hb hη k).comp
      ((tendsto_logThreshold_atTop hsc).comp (tendsto_sub_atTop_nat 2))

end
end PaperIII
