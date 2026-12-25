import PaperIII.QuantitativeEnvelope
import PaperIII.Families
import PaperIII.Margins
import CAFrequency.HullMargins

/-! The exact fitted-slope identity and deterministic face estimate
used in the quantitative results of §6. -/
open CAFrequency Filter Set
open scoped BigOperators Topology
namespace PaperIII
noncomputable section

theorem margin_eq_fitted_logSlope_drop {x y : ℕ → ℝ} (hx : StrictMono x) (hy : StrictMono y)
    {c : ℕ → ℕ} (hc : StrictMono c) (h0 : c 0 = 0)
    (hface : ∀ j, AdjacentContacts x y (c j) (c (j+1))) (i : ℕ) :
    margin x y (i+1) = ((i : ℝ)+2) *
      (Real.log (fittedSlope x y c hc h0 i)-Real.log (fittedSlope x y c hc h0 (i+1))) := by
  have href : IsContact x y 0 := h0 ▸ (hface 0).2.1
  have hb := rightSecants_bddAbove_of_contact hx href (i+1)
  have he := supportingMargin_eq_logSlope_drop hx hy hc h0 hface i
  simp only [supportingMargin] at he
  rw [margin, ite_eq_left ⟨Nat.succ_pos _,hb⟩]
  have h := mul_left_cancel₀ (show ((i+1 : ℕ) : ℝ) ≠ 0 by positivity) he
  rw [h]
  push_cast
  ring

private theorem sum_weighted_successive_drops (b : ℕ → ℝ) (N : ℕ) :
    (∑ i ∈ Finset.range N, ((i : ℝ)+2)*(b i-b (i+1))) =
      (∑ i ∈ Finset.range N, b i)+b 0-((N : ℝ)+1)*b N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Nat.cast_succ]
    ring

/-- Summation by parts with manuscript vertex weights and a geometric reference. -/
theorem sum_margin_eq_fitted_logSlope {x y : ℕ → ℝ} (hx : StrictMono x) (hy : StrictMono y)
    {c : ℕ → ℕ} (hc : StrictMono c) (h0 : c 0 = 0)
    (hface : ∀ j, AdjacentContacts x y (c j) (c (j+1))) (N : ℕ) :
    let b i := Real.log (fittedSlope x y c hc h0 i)
    (∑ i ∈ Finset.range (N+1), margin x y i) =
      (∑ i ∈ Finset.range N, b i)+b 0-((N : ℝ)+1)*b N := by
  dsimp only
  rw [Finset.sum_range_succ']
  simp only [margin, Nat.lt_irrefl, false_and, ite_false, add_zero]
  exact (Finset.sum_congr rfl (fun i _ => margin_eq_fitted_logSlope_drop hx hy hc h0 hface i)).trans
    (sum_weighted_successive_drops _ _)

def slopeEnvelopeDecay (f : ℝ → ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  1-curvature f (Real.exp u)-((k : ℝ)-1)/u

theorem logSlopeEnvelope_hasDerivAt {f : ℝ → ℝ} (hf : Regular f) (k : ℕ) (γ : ℝ)
    {u : ℝ} (hu : 0 < u) (ht : start < Real.exp u) :
    HasDerivAt (logSlopeEnvelope f k γ) (-slopeEnvelopeDecay f k u) u := by
  have h := ((hf.logD ht).comp u (Real.hasDerivAt_exp u))
  have H := ((((Real.hasDerivAt_log hu.ne').const_mul ((k : ℝ)-1)).const_add
    (Real.log (k : ℝ)+(k : ℝ)*γ)).sub (hasDerivAt_id u)).sub h
  convert H using 1
  · rfl
  · unfold slopeEnvelopeDecay curvature
    ring

theorem slopeEnvelopeDecay_arithmeticPower {a β u : ℝ} (ha : 0 < a) (hβ : 0 < β)
    (k : ℕ) (ht : start < Real.exp u) :
    slopeEnvelopeDecay (arithmeticPower a β) k u = a*β*u^(β-1)+(β-(k : ℝ))/u := by
  rw [slopeEnvelopeDecay,curvature_arithmeticPower ha hβ ht,Real.log_exp]
  ring

theorem slopeEnvelopeDecay_arithmeticLogPower {a η u : ℝ} (ha : 0 < a) (hη : 0 < η)
    (k : ℕ) (ht : start < Real.exp u) :
    slopeEnvelopeDecay (arithmeticLogPower a η) k u =
      (a*η*(Real.log u)^(η-1)+(η-1)/Real.log u-(k : ℝ))/u := by
  rw [slopeEnvelopeDecay,curvature_arithmeticLogPower ha hη ht,Real.log_exp]
  simp only [sub_div,add_div]
  ring

private theorem envelope_change_lower {L d : ℝ → ℝ} {a b k : ℝ} (hab : a ≤ b)
    (hD : ∀ u ∈ Icc a b, HasDerivAt L (-d u) u)
    (hd : ∀ u ∈ Ioo a b, k ≤ d u) :
    (b-a)*k ≤ L a-L b := by
  rcases hab.eq_or_lt with rfl | hab'
  · simp
  obtain ⟨w,hw,he⟩ := exists_deriv_eq_slope L hab'
    (fun s hs => (hD s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hD s ⟨hs.1.le,hs.2.le⟩).differentiableAt.differentiableWithinAt)
  rw [(hD w ⟨hw.1.le,hw.2.le⟩).deriv,eq_div_iff (sub_ne_zero.mpr hab'.ne')] at he
  nlinarith only [he,mul_le_mul_of_nonneg_left (hd w hw) (sub_nonneg.mpr hab)]

/-- Endpoint reversal and small envelope error bound the extent of a face
on the log-threshold scale. Only the envelope derivative over the first
unit interval needs a positive lower bound. -/
theorem adjacent_face_logThreshold_bound {x y U : ℕ → ℝ} {L d : ℝ → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) (hU : Monotone U) {l v : ℕ}
    (hface : AdjacentContacts x y l v) {B : ℝ} (hB : 0 ≤ B)
    (hl : |Real.log (edgeSlope x y l)-L (U l)| ≤ B)
    (hr : |Real.log (edgeSlope x y (v-1))-L (U (v-1))| ≤ B)
    (hD : ∀ u ∈ Icc (U l) (U (v-1)), HasDerivAt L (-d u) u)
    (hd : ∀ u ∈ Icc (U l) (U (v-1)), 0 ≤ d u)
    (hlocal : ∀ u ∈ Icc (U l) (U l+1), d (U l)/2 ≤ d u)
    (hsmall : 4*B < d (U l)) :
    U (v-1)-U l ≤ 4*B/d (U l) := by
  let a := U l
  let b := U (v-1)
  let m := min b (a+1)
  have hab : a ≤ b := hU (by have := hface.1; omega)
  have ham : a ≤ m := le_min hab (by linarith)
  have hmb : m ≤ b := min_le_left ..
  have H₁ := envelope_change_lower ham
    (fun u hu => hD u ⟨hu.1,hu.2.trans hmb⟩)
    (fun u hu => hlocal u ⟨hu.1.le, hu.2.le.trans (min_le_right ..)⟩)
  have H₂ := envelope_change_lower hmb
    (fun u hu => hD u ⟨ham.trans hu.1,hu.2⟩)
    (fun u hu => hd u ⟨ham.trans hu.1.le,hu.2.le⟩)
  have hre := adjacent_face_endpoint_reversal hx hface
  have hs := Real.log_le_log (secant_pos hx hy (Nat.lt_succ_self l)) (hre.1.trans hre.2)
  change Real.log (edgeSlope x y l) ≤ Real.log (edgeSlope x y (v-1)) at hs
  have H₃ : L a-L b ≤ 2*B := by
    have H := (abs_le.mp hl).1
    have H' := (abs_le.mp hr).2
    exact show L (U l)-L (U (v-1)) ≤ 2*B by linarith only [hs,H,H']
  have hlt : b < a+1 := by
    by_contra! h
    rw [show m = a+1 from min_eq_right h] at H₁ H₂
    rw [show a+1-a = 1 by ring,one_mul] at H₁
    linarith only [H₁,H₂,H₃,hsmall]
  rw [show m = b from min_eq_left hlt.le] at H₁
  have hp : 0 < d (U l) := by linarith only [hB,hsmall]
  exact (le_div_iff₀ hp).mpr (by linarith only [H₁,H₂,H₃])


private theorem eventually_decay_summary {G d : ℝ → ℝ} (hG : MonotoneOn G (Ici 2))
    (hpos : 0 < G 2) (hlim : Tendsto (fun u => d u/(G u/u)) atTop (𝓝 1)) :
    ∃ c : ℝ, 0 < c ∧ ∃ T : ℝ, 7 ≤ T ∧ ∀ u ≥ T, c/u ≤ d u ∧
      ∀ v ∈ Icc u (u+1), d u/2 ≤ d v := by
  obtain ⟨S,hS⟩ := eventually_atTop.mp (hlim.eventually (Ioo_mem_nhds
    (show (3/4 : ℝ) < 1 by norm_num) (show (1 : ℝ) < 5/4 by norm_num)))
  let T := max S 7
  have hT : 7 ≤ T := le_max_right ..
  have hb (u : ℝ) (hu : T ≤ u) : (3/4 : ℝ)*(G u/u) ≤ d u ∧ d u ≤ (5/4)*(G u/u) := by
    have hu1 : 2 ≤ u := (by norm_num : (2 : ℝ) ≤ 7).trans (hT.trans hu)
    have hGu := hpos.trans_le (hG (mem_Ici.mpr (le_refl (2 : ℝ))) hu1 hu1)
    have hd := hS u ((le_max_left ..).trans hu)
    exact ⟨((lt_div_iff₀ (div_pos hGu (by linarith))).mp hd.1).le,
      ((div_lt_iff₀ (div_pos hGu (by linarith))).mp hd.2).le⟩
  refine ⟨(3/4)*G 2,by positivity,T,hT,fun u hu => ⟨?_,?_⟩⟩
  · have hu1 : 2 ≤ u := (by norm_num : (2 : ℝ) ≤ 7).trans (hT.trans hu)
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (hG (mem_Ici.mpr (le_refl (2 : ℝ))) hu1 hu1)
      (by linarith)) (by norm_num)).trans (hb u hu).1
  · intro v hv
    have hu1 : 2 ≤ u := (by norm_num : (2 : ℝ) ≤ 7).trans (hT.trans hu)
    have hu0 : 0 < u := by linarith
    have hv0 := hu0.trans_le hv.1
    have hGu := hpos.trans_le (hG (mem_Ici.mpr (le_refl (2 : ℝ))) hu1 hu1)
    have he : (7/8 : ℝ)*(G u/u) ≤ G v/v := by
      calc
        _ ≤ G u/v := by
          rw [← mul_div_assoc]
          apply (div_le_div_iff₀ hu0 hv0).mpr
          have h : (7/8 : ℝ)*v ≤ u := by linarith only [hv.2,hT.trans hu]
          nlinarith only [mul_le_mul_of_nonneg_left h hGu.le]
        _ ≤ _ := div_le_div_of_nonneg_right (hG hu1 (hu1.trans hv.1) hv.1) hv0.le
    have H := mul_le_mul_of_nonneg_left he (show (0 : ℝ) ≤ 3/4 by norm_num)
    have hq : (0 : ℝ) ≤ G u/u := (div_pos hGu hu0).le
    linarith only [H,hq,(hb u hu).2,(hb v (hu.trans hv.1)).1]

private theorem arithmeticPower_decay_ratio {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) (k : ℕ) :
    Tendsto (fun u => slopeEnvelopeDecay (arithmeticPower a β) k u/((a*β*u^β)/u)) atTop (𝓝 1) := by
  have H := ((tendsto_rpow_atTop hβ).const_mul_atTop (mul_pos ha hβ)).const_div_atTop (β-(k : ℝ))
  have H := H.const_add (1 : ℝ)
  rw [add_zero] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ), Real.tendsto_exp_atTop.eventually_gt_atTop start]
    with u hu ht
  change 1 + (β-(k : ℝ))/(a*β*u^β) = _
  rw [slopeEnvelopeDecay_arithmeticPower ha hβ k ht,Real.rpow_sub_one hu.ne']
  field_simp [hu.ne',ha.ne',hβ.ne',(Real.rpow_pos_of_pos hu β).ne']

private theorem arithmeticLogPower_decay_ratio {a η : ℝ} (ha : 0 < a) (hη : 1 < η) (k : ℕ) :
    Tendsto (fun u => slopeEnvelopeDecay (arithmeticLogPower a η) k u/
      ((a*η*(Real.log u)^(η-1))/u)) atTop (𝓝 1) := by
  have hη0 := zero_lt_one.trans hη
  have Hnum := ((tendsto_inv_atTop_zero.const_mul (η-1)).comp Real.tendsto_log_atTop).sub
    (tendsto_const_nhds (x := (k : ℝ)))
  have Hdiv := Hnum.div_atTop (((tendsto_rpow_atTop (sub_pos.mpr hη)).comp
    Real.tendsto_log_atTop).const_mul_atTop (mul_pos ha hη0))
  have H := Hdiv.const_add (1 : ℝ)
  rw [add_zero] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ), Real.tendsto_exp_atTop.eventually_gt_atTop start]
    with u hu ht
  have hu0 := zero_lt_one.trans hu
  have hL := Real.log_pos hu
  change 1+((η-1)*(Real.log u)⁻¹-(k : ℝ))/(a*η*(Real.log u)^(η-1)) = _
  rw [slopeEnvelopeDecay_arithmeticLogPower ha hη0 k ht]
  field_simp [hu0.ne', hL.ne',ha.ne',hη0.ne',(Real.rpow_pos_of_pos hL (η-1)).ne']
  ring

theorem arithmeticPower_decay_control {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ T : ℝ, 7 ≤ T ∧ ∀ u ≥ T,
      c/u ≤ slopeEnvelopeDecay (arithmeticPower a β) k u ∧
      ∀ v ∈ Icc u (u+1), slopeEnvelopeDecay (arithmeticPower a β) k u/2 ≤
        slopeEnvelopeDecay (arithmeticPower a β) k v := by
  apply eventually_decay_summary (G := fun u => (a*β)*u^β) _ _ (arithmeticPower_decay_ratio ha hβ k)
  · intro u hu v _ huv
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
      ((by norm_num : (0 : ℝ) ≤ 2).trans hu) huv hβ.le) (by positivity)
  · exact mul_pos (mul_pos ha hβ) (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _)

theorem arithmeticLogPower_decay_control {a η : ℝ} (ha : 0 < a) (hη : 1 < η) (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ T : ℝ, 8 ≤ T ∧ ∀ u ≥ T,
      c/u ≤ slopeEnvelopeDecay (arithmeticLogPower a η) k u ∧
      ∀ v ∈ Icc u (u+1), slopeEnvelopeDecay (arithmeticLogPower a η) k u/2 ≤
        slopeEnvelopeDecay (arithmeticLogPower a η) k v := by
  let G (u : ℝ) := a*η*(Real.log u)^(η-1)
  have hη0 := zero_lt_one.trans hη
  have hG : MonotoneOn G (Ici 2) := by
    intro u hu v _ huv
    have hu1 : 1 < u := (by norm_num : (1 : ℝ) < 2).trans_le hu
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Real.log_pos hu1).le
      (Real.log_le_log (zero_lt_one.trans hu1) huv) (sub_nonneg.mpr hη.le)) (by positivity)
  have hG2 : 0 < G 2 := mul_pos (mul_pos ha hη0)
    (Real.rpow_pos_of_pos (Real.log_pos (by norm_num : 1 < (2 : ℝ))) _)
  obtain ⟨c,hc,T,_,h⟩ := eventually_decay_summary hG hG2 (arithmeticLogPower_decay_ratio ha hη k)
  exact ⟨c,hc,max T 8,le_max_right ..,fun u hu => h u ((le_max_left ..).trans hu)⟩


theorem unconditionalCAError_antitoneOn {c : ℝ} (hc : 0 < c) :
    AntitoneOn (unconditionalCAError c) (Ici 4) := by
  intro u _ v _ h
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (Real.sqrt_le_sqrt h) (neg_nonpos.mpr hc.le))

theorem rhCAError_antitoneOn : AntitoneOn rhCAError (Ici 4) := by
  have hd (u : ℝ) : HasDerivAt rhCAError (Real.exp (-u/2)*(2*u-u^2/2)) u := by
    have H := ((hasDerivAt_id u).pow 2).mul (((hasDerivAt_id u).neg.div_const 2).exp)
    convert H using 1
    · rfl
    · simp only [id_eq,Nat.cast_ofNat,Nat.reduceSubDiff,pow_one,mul_one,Pi.neg_apply,Pi.pow_apply]
      ring
  apply antitoneOn_of_deriv_nonpos (convex_Ici 4)
    (fun u _ => (hd u).continuousAt.continuousWithinAt)
    (fun u _ => (hd u).differentiableAt.differentiableWithinAt)
  intro u hu
  rw [(hd u).deriv]
  rw [interior_Ici] at hu
  apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
  have hu' : 4 < u := hu
  nlinarith only [mul_nonneg (show 0 ≤ u by linarith) (sub_nonneg.mpr hu'.le)]

theorem tendsto_mul_unconditionalCAError {c : ℝ} (hc : 0 < c) :
    Tendsto (fun u => u*unconditionalCAError c u) atTop (𝓝 0) := by
  have hs : Tendsto Real.sqrt atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop ((max b 0)^2)] with u hu
    exact (le_max_left ..).trans ((Real.le_sqrt (le_max_right ..)
      ((sq_nonneg _).trans hu)).mpr hu)
  have H := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 c hc).comp hs
  refine H.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu
  change (Real.sqrt u)^(2 : ℝ)*Real.exp (-c*Real.sqrt u) = _
  rw [Real.rpow_two,Real.sq_sqrt hu]
  rfl

theorem tendsto_mul_rhCAError : Tendsto (fun u => u*rhCAError u) atTop (𝓝 0) := by
  refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 3 (1/2) (by norm_num)).congr (fun u => ?_)
  rw [show u^(3 : ℝ) = u^(3 : ℕ) by exact Real.rpow_natCast _ 3,
    show -(1/2 : ℝ)*u = -u/2 by ring, rhCAError]
  ring

/-- The uniform late-face locality assertion in the variables used in §6.
The hypotheses are the slope envelope and a lower bound and unit-scale
comparison for its decay. -/
theorem ca_adjacent_faces_local_of_envelope {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ}
    {k : ℕ} {f E : ℝ → ℝ} (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hk : 0 < k) (hf : Regular f)
    (hE : AntitoneOn E (Ici 4)) (hposE : ∀ u ≥ 4, 0 ≤ E u)
    (hsmallE : Tendsto (fun u => u*E u) atTop (𝓝 0))
    (hdecay : ∃ c : ℝ, 0 < c ∧ ∃ T : ℝ, 7 ≤ T ∧ ∀ u ≥ T,
      c/u ≤ slopeEnvelopeDecay f k u ∧
        ∀ v ∈ Icc u (u+1), slopeEnvelopeDecay f k u/2 ≤ slopeEnvelopeDecay f k v)
    (hquant : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop,
      |Real.log (edgeSlope (abscissa f a) (caY k a) i) -
        logSlopeEnvelope f k γ (Real.log (z i))| ≤ C*E (Real.log (z i))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ l in atTop, ∀ v,
      AdjacentContacts (abscissa f a) (caY k a) l v →
        Real.log (z (v-1))-Real.log (z l) ≤
          C*E (Real.log (z l))/slopeEnvelopeDecay f k (Real.log (z l)) := by
  obtain ⟨C,hC,hq⟩ := hquant
  obtain ⟨c,hc,T,hT,hd⟩ := hdecay
  obtain ⟨n,hn⟩ := eventually_atTop.mp hq
  let U (i : ℕ) := Real.log (z i)
  have Utop := tendsto_logThreshold_atTop hsc
  have hU : Monotone U := fun i j hij =>
    Real.log_le_log (zero_lt_one.trans (hz.2.1 i)) (hz.1 hij)
  have HT := hsmallE.const_mul (4*C)
  rw [mul_zero] at HT
  have H := HT.eventually (Iio_mem_nhds hc)
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop n,Utop.eventually_ge_atTop T,
    Utop.eventually (Ioi_mem_atTop (Real.log start)), Utop.eventually H] with l hl hUl hstart hratio
  intro v hv
  have hlv : l ≤ v-1 := by have := hv.1; omega
  have hlt : 0 < U l := (by norm_num : (0 : ℝ) < 7).trans_le (hT.trans hUl)
  have h₃ : (4*C)*(U l*E (U l)) < c := hratio
  have h₄ : 4*(C*E (U l)) < slopeEnvelopeDecay f k (U l) := by
    apply lt_of_lt_of_le _ (hd (U l) hUl).1
    apply (lt_div_iff₀ hlt).mpr
    linarith only [h₃,show 4*(C*E (U l))*U l = (4*C)*(U l*E (U l)) by ring]
  have h₅ : ∀ u ∈ Icc (U l) (U (v-1)), HasDerivAt (logSlopeEnvelope f k γ)
      (-slopeEnvelopeDecay f k u) u := by
    intro u hu
    have hp : Real.log start < u := (show Real.log start < U l from hstart).trans_le hu.1
    exact logSlopeEnvelope_hasDerivAt hf k γ (hlt.trans_le hu.1)
      ((Real.log_lt_iff_lt_exp start_pos).mp hp)
  have h₆ : ∀ u ∈ Icc (U l) (U (v-1)), 0 ≤ slopeEnvelopeDecay f k u := by
    intro u hu
    exact (div_pos hc (hlt.trans_le hu.1)).le.trans (hd u (hUl.trans hu.1)).1
  have hU4 : 4 ≤ U l := (by norm_num : (4 : ℝ) ≤ 7).trans (hT.trans hUl)
  have hEnd := (hn (v-1) (hl.trans hlv)).trans
    (mul_le_mul_of_nonneg_left (hE hU4 (hU4.trans (hU hlv)) (hU hlv)) hC)
  have H := adjacent_face_logThreshold_bound (abscissa_strict ha hf) (caY_strictMono ha hk) hU hv
    (mul_nonneg hC (hposE _ hU4)) (hn l hl) hEnd h₅ h₆ (hd (U l) hUl).2 h₄
  simpa only [U,mul_assoc] using H


/-- The arithmetic-family part of Theorem 4 concerning uniform
endpoint locality, with the two error rates of Lemma 4. -/
theorem ca_arithmetic_face_locality {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ} {k : ℕ}
    {f E : ℝ → ℝ} (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hk : 0 < k)
    (hfamily : (∃ b β : ℝ, 0 < b ∧ 0 < β ∧ β < 1 ∧ f = arithmeticPower b β) ∨
      ∃ b η : ℝ, 0 < b ∧ 1 < η ∧ f = arithmeticLogPower b η)
    (hrate : (∃ c : ℝ, 0 < c ∧ E = unconditionalCAError c) ∨ E = rhCAError)
    (hquant : CAQuantitativeLogScales a z γ E) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ l in atTop, ∀ v,
      AdjacentContacts (abscissa f a) (caY k a) l v →
        Real.log (z (v-1))-Real.log (z l) ≤
          C*E (Real.log (z l))/slopeEnvelopeDecay f k (Real.log (z l))) ∧
    ∀ ε > (0 : ℝ), ∀ᶠ l in atTop, ∀ v,
      AdjacentContacts (abscissa f a) (caY k a) l v → z (v-1)/z l ≤ 1+ε := by
  have ⟨hf,hcurv,hdecay⟩ : Regular f ∧ Tendsto (curvature f) atTop (𝓝 1) ∧
      (∃ c : ℝ, 0 < c ∧ ∃ T : ℝ, 7 ≤ T ∧ ∀ u ≥ T,
        c/u ≤ slopeEnvelopeDecay f k u ∧
          ∀ v ∈ Icc u (u+1), slopeEnvelopeDecay f k u/2 ≤ slopeEnvelopeDecay f k v) := by
    rcases hfamily with ⟨b,β,hb,hβ,hβ',rfl⟩ | ⟨b,η,hb,hη,rfl⟩
    · exact ⟨arithmeticPower_regular hb hβ,tendsto_curvature_arithmeticPower hb hβ hβ',
        arithmeticPower_decay_control hb hβ k⟩
    · obtain ⟨c,hc,T,hT,h⟩ := arithmeticLogPower_decay_control hb hη k
      exact ⟨arithmeticLogPower_regular hb (zero_lt_one.trans hη),
        tendsto_curvature_arithmeticLogPower hb hη,
        ⟨c,hc,T,(by norm_num : (7 : ℝ) ≤ 8).trans hT,h⟩⟩
  have ⟨hE,hpos,hsmall,hq⟩ : AntitoneOn E (Ici 4) ∧ (∀ u ≥ 4, 0 ≤ E u) ∧
      Tendsto (fun u => u*E u) atTop (𝓝 0) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop,
        |Real.log (edgeSlope (abscissa f a) (caY k a) i) -
          logSlopeEnvelope f k γ (Real.log (z i))| ≤ C*E (Real.log (z i))) := by
    rcases hrate with ⟨c,hc,rfl⟩ | rfl
    · exact ⟨unconditionalCAError_antitoneOn hc,fun _ _ => Real.exp_nonneg _,
        tendsto_mul_unconditionalCAError hc,
        ca_log_slope_quantitative_unconditional ha hz hsc hk hf hcurv hc hquant⟩
    · refine ⟨rhCAError_antitoneOn,fun u _ => ?_,tendsto_mul_rhCAError,
        ca_log_slope_quantitative_of_rh_inputs ha hz hsc hk hf hcurv hquant⟩
      unfold rhCAError
      positivity
  have hbound := ca_adjacent_faces_local_of_envelope ha hz hsc hk hf hE hpos hsmall hdecay hq
  refine ⟨hbound,fun ε hε => ?_⟩
  obtain ⟨C,hC,hbound⟩ := hbound
  obtain ⟨c,hc,T,hT,hd⟩ := hdecay
  have hε' : 0 < Real.log (1+ε) := Real.log_pos (by linarith)
  have HT := hsmall.const_mul (C/c)
  rw [mul_zero] at HT
  have hlog := (tendsto_logThreshold_atTop hsc).eventually (HT.eventually (Iio_mem_nhds hε'))
  filter_upwards [hbound,hlog,(tendsto_logThreshold_atTop hsc).eventually_ge_atTop T]
    with l hl hnear hlarge
  intro v hv
  let u := Real.log (z l)
  have hu : 0 < u := Real.log_pos (hz.2.1 l)
  have hb : (0 : ℝ) ≤ C*E u := mul_nonneg hC (hpos _ ((by norm_num : (4 : ℝ) ≤ 7).trans (hT.trans hlarge)))
  have hb' := div_le_div_of_nonneg_left hb (div_pos hc hu) (hd u hlarge).1
  have he : C*E u/(c/u) = (C/c)*(u*E u) := by field_simp [hu.ne',hc.ne']
  have hh : Real.log (z (v-1))-Real.log (z l) < Real.log (1+ε) :=
    ((hl v hv).trans (hb'.trans_eq he)).trans_lt (show (C/c)*(u*E u) < _ from hnear)
  have hp (i : ℕ) : 0 < z i := zero_lt_one.trans (hz.2.1 i)
  apply (Real.log_le_log_iff (div_pos (hp _) (hp _)) (by positivity)).mp
  rw [Real.log_div (hp _).ne' (hp _).ne']
  exact hh.le


private theorem eventually_decay_upper_compare {G d : ℝ → ℝ} {M : ℝ}
    (hM : 0 < M) (hG : ∀ u ≥ 2, 0 < G u)
    (hlim : Tendsto (fun u => d u/(G u/u)) atTop (𝓝 1))
    (hdouble : ∀ u ≥ 2, ∀ v, u ≤ v → v ≤ 2*u → G v ≤ M*G u) :
    ∀ᶠ u : ℝ in atTop, ∀ v, u ≤ v → v ≤ 2*u → d v ≤ 4*M*d u := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (hlim.eventually (Ioo_mem_nhds
    (by norm_num : (1/2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (2 : ℝ)] with u hTu hu
  intro v huv hv
  have hp : 0 < u := by linarith
  have hq := hp.trans_le huv
  have hu' := hT u hTu
  have hv' := hT v (hTu.trans huv)
  have hlo := (lt_div_iff₀ (div_pos (hG u hu) hp)).mp hu'.1
  have hhi := (div_lt_iff₀ (div_pos (hG v (hu.trans huv)) hq)).mp hv'.2
  have hscale : G v/v ≤ M*(G u/u) := by
    rw [← mul_div_assoc]
    exact (div_le_div_of_nonneg_right (hdouble u hu v huv hv) hq.le).trans
      (div_le_div_of_nonneg_left (mul_nonneg hM.le (hG u hu).le) hp huv)
  have H := mul_le_mul_of_nonneg_left hscale (by norm_num : (0 : ℝ) ≤ 2)
  have H' := mul_le_mul_of_nonneg_left hlo.le (show 0 ≤ 4*M by positivity)
  linarith only [hhi,H,H']

theorem arithmetic_envelope_decay_upper_compare {f : ℝ → ℝ} (k : ℕ)
    (hfamily : (∃ b β : ℝ, 0 < b ∧ 0 < β ∧ β < 1 ∧ f = arithmeticPower b β) ∨
      ∃ b η : ℝ, 0 < b ∧ 1 < η ∧ f = arithmeticLogPower b η) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ u : ℝ in atTop, ∀ v, u ≤ v → v ≤ 2*u →
      slopeEnvelopeDecay f k v ≤ C*slopeEnvelopeDecay f k u := by
  rcases hfamily with ⟨b,β,hb,hβ,_,rfl⟩ | ⟨b,η,hb,hη,rfl⟩
  · have hM : 0 < (2 : ℝ)^β := Real.rpow_pos_of_pos (by norm_num) _
    refine ⟨4*(2 : ℝ)^β,by positivity,eventually_decay_upper_compare hM (G := fun u => b*β*u^β)
      (fun u hu => mul_pos (mul_pos hb hβ) (Real.rpow_pos_of_pos (by linarith) _))
      (arithmeticPower_decay_ratio hb hβ k) ?_⟩
    intro u hu v huv hv
    have hu0 : 0 ≤ u := by linarith
    have h := Real.rpow_le_rpow (hu0.trans huv) hv hβ.le
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hu0] at h
    linarith only [mul_le_mul_of_nonneg_left h (mul_pos hb hβ).le]
  · have hη0 := zero_lt_one.trans hη
    have hM : 0 < (2 : ℝ)^(η-1) := Real.rpow_pos_of_pos (by norm_num) _
    refine ⟨4*(2 : ℝ)^(η-1),by positivity,eventually_decay_upper_compare hM
      (G := fun u => b*η*(Real.log u)^(η-1))
      (fun u hu => mul_pos (mul_pos hb hη0) (Real.rpow_pos_of_pos (Real.log_pos (by linarith)) _))
      (arithmeticLogPower_decay_ratio hb hη k) ?_⟩
    intro u hu v huv hv
    have hL : Real.log v ≤ 2*Real.log u := by
      have h := Real.log_le_log (by linarith) hv
      rw [Real.log_mul (by norm_num) (by linarith)] at h
      linarith only [h,Real.log_le_log (by norm_num : (0 : ℝ) < 2) hu]
    have h := Real.rpow_le_rpow (Real.log_nonneg (by linarith)) hL (sub_nonneg.mpr hη.le)
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (Real.log_nonneg (by linarith))] at h
    linarith only [mul_le_mul_of_nonneg_left h (mul_pos hb hη0).le]

end
end PaperIII
