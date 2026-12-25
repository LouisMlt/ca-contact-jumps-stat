import PaperIII.RobinGapBounds

/-! The mean-margin part of Theorem 5. The proof uses the fitted-slope
bounds, exact summation by parts, and ordinary full-sequence CA scales. -/
open CAFrequency FixedLevelFaithful Filter Set
open scoped BigOperators Topology
namespace PaperIII
noncomputable section

private def timeModel (i : ℕ) : ℝ := ((i : ℝ)+8)*Real.log ((i : ℝ)+8)

private theorem timeModel_pos (i : ℕ) : 0 < timeModel i := by
  unfold timeModel
  exact mul_pos (by positivity) (Real.log_pos (by linarith only [Nat.cast_nonneg (α := ℝ) i]))

private theorem time_ratio_timeModel {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ}
    (ha : CATailEnumeration a) (hsc : CAThresholdScales a z γ) :
    Tendsto (fun i => time a i/timeModel i) atTop (𝓝 1) := by
  let V (i : ℕ) := (i : ℝ)+2
  let W (i : ℕ) := (i : ℝ)+8
  have ht (i : ℕ) : 0 < time a i := start_pos.trans_le (time_ge ha i)
  have hV (i : ℕ) : 1 < V i := by dsimp [V]; linarith only [Nat.cast_nonneg (α := ℝ) i]
  have hW (i : ℕ) : 1 < W i := by dsimp [W]; linarith only [Nat.cast_nonneg (α := ℝ) i]
  have H := Real.continuous_exp.continuousAt.tendsto.comp hsc.abscissa
  rw [Real.exp_zero] at H
  have H₁ : Tendsto (fun i => time a i/(V i*Real.log (V i))) atTop (𝓝 1) := by
    refine H.congr fun i => ?_
    change Real.exp (Real.log (time a i)-(Real.log (V i)+Real.log (Real.log (V i)))) = _
    rw [← Real.log_mul (zero_lt_one.trans (hV i)).ne' (Real.log_pos (hV i)).ne',Real.exp_sub,
      Real.exp_log (ht i),Real.exp_log (mul_pos (zero_lt_one.trans (hV i)) (Real.log_pos (hV i)))]
  have Wtop : Tendsto W atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have H₂ := (tendsto_inv_atTop_zero.comp Wtop).const_mul (6 : ℝ)
  rw [mul_zero] at H₂
  have H₃ : Tendsto (fun i => V i/W i) atTop (𝓝 1) := by
    have H := H₂.const_sub (1 : ℝ)
    rw [sub_zero] at H
    refine H.congr fun i => ?_
    change 1-6*(W i)⁻¹ = V i/W i
    field_simp [(zero_lt_one.trans (hW i)).ne']
    dsimp [V,W]
    ring
  have H₄ := Real.continuousAt_log one_ne_zero |>.tendsto.comp H₃
  rw [Real.log_one] at H₄
  have H₅ : Tendsto (fun i => Real.log (V i)/Real.log (W i)) atTop (𝓝 1) := by
    have H := (H₄.div_atTop (Real.tendsto_log_atTop.comp Wtop)).const_add 1
    rw [add_zero] at H
    refine H.congr fun i => ?_
    change 1+Real.log (V i/W i)/Real.log (W i) = _
    rw [Real.log_div (zero_lt_one.trans (hV i)).ne' (zero_lt_one.trans (hW i)).ne']
    field_simp [(Real.log_pos (hW i)).ne']
    ring
  have H := (H₁.mul H₃).mul H₅
  simp only [mul_one] at H
  refine H.congr fun i => ?_
  unfold timeModel
  change _ = time a i/(W i*Real.log (W i))
  field_simp [(zero_lt_one.trans (hV i)).ne',(zero_lt_one.trans (hW i)).ne',
    (Real.log_pos (hV i)).ne',(Real.log_pos (hW i)).ne']

private theorem sum_inv_sqrt_timeModel_bound (N : ℕ) :
    (∑ i ∈ Finset.range N, (Real.sqrt (timeModel i))⁻¹) ≤
      12*Real.sqrt (((N : ℝ)+8)/Real.log ((N : ℝ)+8)) := by
  let F (t : ℝ) := Real.sqrt (t/Real.log t)
  have hD (t : ℝ) (ht : 8 ≤ t) :
      HasDerivAt F ((1-(Real.log t)⁻¹)/(2*Real.sqrt (t*Real.log t))) t := by
    have ht0 : 0 < t := by linarith
    have hl := Real.log_pos (by linarith : 1 < t)
    have h := ((hasDerivAt_id t).div (Real.hasDerivAt_log ht0.ne') hl.ne').sqrt
      (div_pos ht0 hl).ne'
    change HasDerivAt F ((1*Real.log t-t*t⁻¹)/(Real.log t)^2/(2*Real.sqrt (t/Real.log t))) t at h
    convert h using 1
    have hS : Real.sqrt (t/Real.log t)*Real.log t = Real.sqrt (t*Real.log t) := by
      rw [Real.sqrt_div ht0.le,Real.sqrt_mul ht0.le]
      field_simp [(Real.sqrt_pos.mpr hl).ne']
      exact (Real.sq_sqrt hl.le).symm
    rw [← hS,mul_inv_cancel₀ ht0.ne',one_mul]
    field_simp [hl.ne',(Real.sqrt_pos.mpr (div_pos ht0 hl)).ne']
  have hterm (i : ℕ) :
      (Real.sqrt (timeModel i))⁻¹ ≤ 12*(F ((i : ℝ)+9)-F ((i : ℝ)+8)) := by
    let x := (i : ℝ)+8
    let y := (i : ℝ)+9
    have hx : 8 ≤ x := by dsimp [x]; linarith only [Nat.cast_nonneg (α := ℝ) i]
    have hxy : x < y := by dsimp [x,y]; linarith
    obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope F hxy
      (fun s hs => (hD s (hx.trans hs.1)).continuousAt.continuousWithinAt)
      (fun s hs => (hD s (hx.trans hs.1.le)).differentiableAt.differentiableWithinAt)
    have ht8 := hx.trans ht.1.le
    have hlt : 1 < Real.log t := by
      exact (Real.lt_log_iff_exp_lt (by linarith)).mpr (Real.exp_one_lt_three.trans_le (by linarith))
    have hlt' : (3/2 : ℝ) ≤ Real.log t := by
      have h := Real.exp_one_lt_three
      have H : Real.exp (3/2) < 8 := by
        have h₁ : Real.exp (1/2) ≤ 2 := by
          have h₂ : (Real.exp (1/2))^2 = Real.exp 1 := by rw [pow_two,← Real.exp_add,show (1/2 : ℝ)+1/2=1 by norm_num]
          nlinarith only [h,h₂,Real.exp_pos (1/2)]
        rw [show (3/2 : ℝ)=1+1/2 by norm_num,Real.exp_add]
        exact (mul_le_mul h.le h₁ (Real.exp_pos _).le (by norm_num)).trans_lt (by norm_num)
      exact ((Real.lt_log_iff_exp_lt (by linarith)).mpr (H.trans_le ht8)).le
    have h₁ : (1/3 : ℝ) ≤ 1-(Real.log t)⁻¹ := by
      have H := inv_anti₀ (by norm_num : (0 : ℝ) < 3/2) hlt'
      norm_num at H
      linarith
    have htx : t ≤ 2*x := by dsimp [x,y] at *; linarith only [ht.2,hx]
    have hlog : Real.log t ≤ 2*Real.log x := by
      have H := Real.log_le_log (by linarith) htx
      rw [Real.log_mul (by norm_num) (by linarith)] at H
      linarith only [H,Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : 2 ≤ x)]
    have hs : Real.sqrt (t*Real.log t) ≤ 2*Real.sqrt (timeModel i) := by
      have H := mul_le_mul htx hlog (zero_lt_one.trans hlt).le (by positivity)
      change t*Real.log t ≤ (2*x)*(2*Real.log x) at H
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (H.trans_eq (by change _ = 2^2*(x*Real.log x); ring))
    have hp : 0 < Real.sqrt (t*Real.log t) := by positivity [show 0 < t by linarith]
    have H : 1/(12*Real.sqrt (timeModel i)) ≤
        (1-(Real.log t)⁻¹)/(2*Real.sqrt (t*Real.log t)) := by
      calc
        _ = (1/3)/(4*Real.sqrt (timeModel i)) := by ring
        _ ≤ (1/3)/(2*Real.sqrt (t*Real.log t)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith only [hs])
        _ ≤ _ := div_le_div_of_nonneg_right h₁ (by positivity)
    rw [(hD t ht8).deriv,show y-x=1 by dsimp [x,y]; ring,div_one] at he
    rw [he] at H
    have HR : (Real.sqrt (timeModel i))⁻¹ = 12*(1/(12*Real.sqrt (timeModel i))) := by
      field_simp [(Real.sqrt_pos.mpr (timeModel_pos i)).ne']
    rw [HR]
    exact mul_le_mul_of_nonneg_left H (by norm_num)
  calc
    _ ≤ ∑ i ∈ Finset.range N, 12*(F ((i : ℝ)+9)-F ((i : ℝ)+8)) :=
      Finset.sum_le_sum fun i _ => hterm i
    _ = 12*(F ((N : ℝ)+8)-F 8) := by
      rw [← Finset.mul_sum]
      congr 1
      have H := Finset.sum_range_sub (fun n : ℕ => F ((n : ℝ)+8)) N
      simpa only [Nat.cast_succ,Nat.cast_zero,zero_add,show ∀ x : ℝ, x+1+8=x+9 by intro x; ring] using H
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_self _ (Real.sqrt_nonneg _)) (by norm_num)

theorem exp_neg_half_log_time {a : ℕ → ℕ} (ha : CATailEnumeration a) (i : ℕ) :
    Real.exp (-robinLogTime a i/2) = (Real.sqrt (time a i))⁻¹ := by
  have ht := start_pos.trans_le (time_ge ha i)
  rw [show -robinLogTime a i/2 = -(robinLogTime a i/2) by ring,Real.exp_neg,
    Real.sqrt_eq_rpow,Real.rpow_def_of_pos ht,robinLogTime]
  ring_nf

theorem ca_inverse_sqrt_time_sum_bound {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ}
    (ha : CATailEnumeration a) (hsc : CAThresholdScales a z γ) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N in atTop,
      (∑ i ∈ Finset.range N, Real.exp (-robinLogTime a i/2)) ≤
        B*((N : ℝ)*Real.exp (-robinLogTime a N/2)) := by
  let v (i : ℕ) := Real.exp (-robinLogTime a i/2)
  let q (i : ℕ) := (Real.sqrt (timeModel i))⁻¹
  let F (N : ℕ) := Real.sqrt (((N : ℝ)+8)/Real.log ((N : ℝ)+8))
  have hv (i : ℕ) : 0 < v i := Real.exp_pos _
  have hq (i : ℕ) : 0 < q i := inv_pos.mpr (Real.sqrt_pos.mpr (timeModel_pos i))
  have HR := time_ratio_timeModel ha hsc
  have Hsqrt : Tendsto (fun i => v i/q i) atTop (𝓝 1) := by
    have H := (HR.inv₀ one_ne_zero).sqrt
    simp only [inv_one,Real.sqrt_one] at H
    refine H.congr fun i => ?_
    dsimp only [v,q]
    rw [exp_neg_half_log_time ha,inv_div,Real.sqrt_div (timeModel_pos i).le,div_inv_eq_mul,div_eq_mul_inv]
    ring
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (Hsqrt.eventually (Ioo_mem_nhds
    (by norm_num : (1/2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)))
  have ht (i : ℕ) (hi : N₀ ≤ i) : v i ≤ 2*q i ∧ q i ≤ 2*v i := by
    have H := hN₀ i hi
    exact ⟨((div_lt_iff₀ (hq i)).mp H.2).le,
      by have h := (lt_div_iff₀ (hq i)).mp H.1; linarith only [h]⟩
  let K := ∑ i ∈ Finset.range N₀, v i
  have VQ (N : ℕ) : F N = ((N : ℝ)+8)*q N := by
    have hn : 0 < (N : ℝ)+8 := by positivity
    have hL : 0 < Real.log ((N : ℝ)+8) := Real.log_pos (by linarith only [Nat.cast_nonneg (α := ℝ) N])
    unfold F q timeModel
    rw [Real.sqrt_div hn.le,Real.sqrt_mul hn.le,← div_eq_mul_inv]
    field_simp [(Real.sqrt_pos.mpr hn).ne',(Real.sqrt_pos.mpr hL).ne']
    exact Real.sq_sqrt hn.le
  have HT : Tendsto F atTop atTop := by
    have H : Tendsto (fun x : ℝ => x/Real.log x) atTop atTop := by
      have H' : Tendsto (fun x : ℝ => Real.log x/x) atTop (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
        · simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
        · filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
          exact div_pos (Real.log_pos hx) (zero_lt_one.trans hx)
      exact H'.inv_tendsto_nhdsGT_zero.congr (fun _ => inv_div ..)
    have HS : Tendsto Real.sqrt atTop atTop := by
      refine tendsto_atTop.2 fun b => (eventually_ge_atTop ((max b 0)^2)).mono fun x hx =>
        (le_max_left ..).trans ((Real.le_sqrt (le_max_right ..) ((sq_nonneg _).trans hx)).mpr hx)
    exact HS.comp (H.comp (tendsto_atTop_add_const_right _ 8 tendsto_natCast_atTop_atTop))
  refine ⟨100,by norm_num,?_⟩
  filter_upwards [eventually_ge_atTop N₀,HT.eventually_ge_atTop K,eventually_ge_atTop (8 : ℕ)]
    with N hN hK h₈
  have Hsum : (∑ i ∈ Finset.range N, v i) ≤ K+24*F N := by
    rw [← Finset.sum_range_add_sum_Ico _ hN]
    have H : (∑ i ∈ Finset.Ico N₀ N, v i) ≤ 24*F N := by
      calc
        _ ≤ ∑ i ∈ Finset.Ico N₀ N, 2*q i :=
          Finset.sum_le_sum fun i hi => (ht i (Finset.mem_Ico.mp hi).1).1
        _ ≤ ∑ i ∈ Finset.range N, 2*q i :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun i hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2) (fun i _ _ => by positivity [hq i])
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact (mul_le_mul_of_nonneg_left (sum_inv_sqrt_timeModel_bound N) (by norm_num)).trans_eq (by ring)
    exact add_le_add (le_refl K) H
  have HQ : F N ≤ 4*((N : ℝ)*v N) := by
    rw [VQ]
    have h₈' : (8 : ℝ) ≤ N := by exact_mod_cast h₈
    exact (mul_le_mul (show (N : ℝ)+8 ≤ 2*N by linarith) (ht N hN).2 (hq N).le
      (by positivity)).trans_eq (by ring)
  exact Hsum.trans (by linarith only [hK,HQ])


private theorem ca_robin_fitted_log_excess_bounds {a : ℕ → ℕ} {z : ℕ → ℝ} {γ c C : ℝ} {k : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hk : 0 < k) (hc : 0 < c) (hC : c ≤ C)
    (hRam : CARamanujanOrderOneBounds a γ c C) {v : ℕ → ℕ} (hv : StrictMono v) (hv0 : v 0 = 0)
    (hf : ∀ j, AdjacentContacts (abscissa (robinPower k) a) (caY k a) (v j) (v (j+1))) :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ᶠ i in atTop,
      let q := Real.log (fittedSlope (abscissa (robinPower k) a) (caY k a) v hv hv0 i) -
        Real.log ((Real.exp γ)^k)
      b*Real.exp (-robinLogTime a i/2) ≤ q ∧ q ≤ B*Real.exp (-robinLogTime a i/2) := by
  let L := (Real.exp γ)^k
  let M := fittedSlope (abscissa (robinPower k) a) (caY k a) v hv hv0
  have hL : 0 < L := pow_pos (Real.exp_pos _) _
  obtain ⟨b,B,hb,hB,H⟩ := ca_robin_fitted_excess_bounds ha hz hsc hk hc hC hRam hv hv0 hf
  have hV : Tendsto (fun i => Real.exp (-robinLogTime a i/2)) atTop (𝓝 0) := by
    have H := (tendsto_neg_atTop_atBot.comp (robinLogTime_tendsto_atTop ha)).const_mul_atBot
      (by norm_num : (0 : ℝ) < 1/2)
    refine (Real.tendsto_exp_atBot.comp H).congr (fun i => ?_)
    change Real.exp (1/2*(-robinLogTime a i)) = _
    congr 1
    ring
  have hB' := (hV.const_mul B)
  rw [mul_zero] at hB'
  refine ⟨b/(2*L),B/L,by positivity,by positivity,?_⟩
  filter_upwards [H,hB'.eventually (Iio_mem_nhds hL)] with i hi hi'
  let t := Real.exp (-robinLogTime a i/2)
  change b*t ≤ M i-L ∧ M i-L ≤ B*t at hi
  change B*t < L at hi'
  have ht : 0 < t := Real.exp_pos _
  have hm : 0 < M i := by linarith only [hi.1,mul_pos hb ht,hL]
  have hm' : M i ≤ 2*L := by linarith only [hi.2,hi']
  have hu := Real.log_le_sub_one_of_pos (div_pos hm hL)
  have hl := Real.one_sub_inv_le_log_of_pos (div_pos hm hL)
  rw [Real.log_div hm.ne' hL.ne',← div_self hL.ne',← sub_div] at hu
  rw [Real.log_div hm.ne' hL.ne',inv_div,← div_self hm.ne',← sub_div] at hl
  change b/(2*L)*t ≤ Real.log (M i)-Real.log L ∧ _ ≤ B/L*t
  constructor
  · rw [div_mul_eq_mul_div]
    exact ((div_le_div_of_nonneg_left (mul_nonneg hb.le ht.le) hm hm').trans
      (div_le_div_of_nonneg_right hi.1 hm.le)).trans hl
  · rw [div_mul_eq_mul_div]
    exact hu.trans (div_le_div_of_nonneg_right hi.2 hL.le)

private theorem timeModel_prefix_ratio {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ}
    (ha : CATailEnumeration a) (hsc : CAThresholdScales a z γ) {d : ℕ} (hd : 1 ≤ d) :
    ∀ᶠ N in atTop, time a (N/d) ≤ (8/(d : ℝ))*time a N := by
  have hd0 : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have htop : Tendsto (fun N => N/d) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop (b*d)] with N hN
    exact (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr hN
  have H := (time_ratio_timeModel ha hsc).eventually (Ioo_mem_nhds
    (by norm_num : (1/2 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2))
  filter_upwards [H,htop.eventually H,eventually_ge_atTop (8*d)] with N hN hm hlarge
  let m := N/d
  have hmN : m ≤ N := Nat.div_le_self ..
  have hlarge' := (Nat.cast_le (α := ℝ)).mpr hlarge
  push_cast at hlarge'
  have hm' : (m : ℝ) ≤ (N : ℝ)/(d : ℝ) :=
    (le_div_iff₀ hd0).mpr (by exact_mod_cast (Nat.div_mul_le_self N d))
  have hs : (m : ℝ)+8 ≤ (2/(d : ℝ))*((N : ℝ)+8) := by
    apply (le_div_iff₀ hd0).mp at hm'
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hd0).mpr
    nlinarith only [hm',hlarge',show (0 : ℝ) ≤ (N : ℝ) by positivity]
  have hlog := Real.log_le_log (by positivity : 0 < (m : ℝ)+8)
    (add_le_add (show (m : ℝ) ≤ N by exact_mod_cast hmN) (le_refl (8 : ℝ)))
  have ht : timeModel m ≤ (2/(d : ℝ))*timeModel N := by
    unfold timeModel
    exact (mul_le_mul hs hlog (Real.log_pos (by linarith only [Nat.cast_nonneg (α := ℝ) m])).le
      (by positivity)).trans_eq (by ring)
  have hmT : time a m ≤ 2*timeModel m := ((div_lt_iff₀ (timeModel_pos m)).mp hm.2).le
  have hNT : timeModel N ≤ 2*time a N := by
    have H := (lt_div_iff₀ (timeModel_pos N)).mp hN.1
    linarith only [H]
  exact hmT.trans ((mul_le_mul_of_nonneg_left
    (ht.trans (mul_le_mul_of_nonneg_left hNT (by positivity))) (by norm_num)).trans_eq (by ring))

/-- The order of the mean margin in (8). The prefix ends at state N
in zero-based indices, so its manuscript length is N+1. -/
theorem ca_robin_mean_margin_two_sided {a : ℕ → ℕ} {z : ℕ → ℝ} {γ c C : ℝ} {k : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hk : 0 < k) (hc : 0 < c) (hC : c ≤ C)
    (hRam : CARamanujanOrderOneBounds a γ c C) (hRobin : StrictRobinOnTail a γ) :
    ∃ b B : ℝ, 0 < b ∧ 0 < B ∧ ∀ᶠ N in atTop,
      let F := prefixMean (margin (abscissa (robinPower k) a) (caY k a)) (N+1)
      b*Real.exp (-robinLogTime a N/2) ≤ F ∧ F ≤ B*Real.exp (-robinLogTime a N/2) := by
  let x := abscissa (robinPower k) a
  let y := caY k a
  let w (i : ℕ) := Real.exp (-robinLogTime a i/2)
  have hw (i : ℕ) : 0 < w i := Real.exp_pos _
  have hdef := robinDeficit_tendsto_zero_of_ramanujan ha hsc hk hc hC hRam
  have hcof := ca_max_preserving_cofinal ha hk hRobin hdef
  have hx := abscissa_strict ha (robinPower_regular hk)
  have hy := caY_strictMono ha hk
  obtain ⟨v,hv,hv0,hface,_⟩ := exists_complete_face_enumeration hx hy (fun N => by
    obtain ⟨i,hi,hi'⟩ := hcof N
    exact ⟨i,hi,maxPreservingContact_contact hi'⟩)
  let q (i : ℕ) := Real.log (fittedSlope x y v hv hv0 i)-Real.log ((Real.exp γ)^k)
  obtain ⟨b,B,hb,hB,H⟩ := ca_robin_fitted_log_excess_bounds ha hz hsc hk hc hC hRam hv hv0 hface
  obtain ⟨J,hJ⟩ := eventually_atTop.mp H
  have hMargin (i : ℕ) : margin x y (i+1) = ((i : ℝ)+2)*(q i-q (i+1)) := by
    rw [margin_eq_fitted_logSlope_drop hx hy hv hv0 hface]
    unfold q
    ring
  have hdiff (i : ℕ) : 0 ≤ q i-q (i+1) :=
    nonneg_of_mul_nonneg_right ((hMargin i) ▸ margin_nonneg x y (i+1)) (by positivity)
  have hsum (N : ℕ) : (∑ i ∈ Finset.range (N+1), margin x y i) =
      (∑ i ∈ Finset.range N, q i)+q 0-((N : ℝ)+1)*q N := by
    rw [Finset.sum_range_succ']
    have h₀ : margin x y 0 = 0 := by simp [margin]
    rw [h₀,add_zero,← sum_weighted_successive_drops]
    exact Finset.sum_congr rfl fun i _ => hMargin i
  obtain ⟨A,hA,hSum⟩ := ca_inverse_sqrt_time_sum_bound ha hsc
  have hd : ∃ d : ℕ, 1 < d ∧ (8/(d : ℝ)) ≤ (b/(2*B))^2 := by
    have hq : 0 < (b/(2*B))^2 := pow_pos (div_pos hb (by positivity)) _
    obtain ⟨d,hd⟩ := exists_nat_gt (max (8/(b/(2*B))^2) 1)
    have hd' := (lt_of_le_of_lt (le_max_right ..) hd : (1 : ℝ) < d)
    refine ⟨d,by exact_mod_cast hd',?_⟩
    exact (div_le_iff₀ (zero_lt_one.trans hd')).mpr (by
      have hh := (div_lt_iff₀ hq).mp ((le_max_left ..).trans_lt hd)
      linarith only [hh,show (d : ℝ)*(b/(2*B))^2 = (b/(2*B))^2*d by ring])
  obtain ⟨d,hd,hd'⟩ := hd
  have hdt : Tendsto (fun N => N/d) atTop atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [eventually_ge_atTop (n*d)] with N hN
    exact (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr hN
  let P := ∑ i ∈ Finset.range J, |q i|
  have hP : 0 ≤ P := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let M := 3*(P+|q 0|)+A*B
  have hM : 0 < M := by dsimp [M]; positivity
  have hd0 : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hUpperTime := (time_ratio_timeModel ha hsc).eventually
    (Iio_mem_nhds (show (1 : ℝ) < 2 by norm_num))
  refine ⟨B/(4*(d : ℝ)),M,by positivity,hM,?_⟩
  filter_upwards [eventually_ge_atTop J,eventually_ge_atTop (8 : ℕ),
    hdt.eventually_ge_atTop J,eventually_ge_atTop (2*d),hSum,hUpperTime,
    timeModel_prefix_ratio ha hsc hd.le] with N hNJ h₈ hmJ hNd hSN htN htM
  let m := N/d
  let S := ∑ i ∈ Finset.range (N+1), margin x y i
  have hN0 : 0 < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmN : m < N := Nat.div_lt_self (by omega) hd
  have Hq : 0 < q N := (mul_pos hb (hw N)).trans_le (hJ N hNJ).1
  have htime : 0 < time a N := start_pos.trans_le (time_ge ha N)
  have htimeM : 0 < time a m := start_pos.trans_le (time_ge ha m)
  have HNm : time a m ≤ (b/(2*B))^2*time a N :=
    htM.trans (mul_le_mul_of_nonneg_right hd' htime.le)
  have hsqrt : Real.sqrt (time a m) ≤ (b/(2*B))*Real.sqrt (time a N) := by
    have H := Real.sqrt_le_sqrt HNm
    rwa [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity)] at H
  have hwratio : 2*B*w N ≤ b*w m := by
    dsimp only [w]
    rw [exp_neg_half_log_time ha,exp_neg_half_log_time ha,← div_eq_mul_inv,← div_eq_mul_inv]
    apply (div_le_div_iff₀ (Real.sqrt_pos.mpr htime) (Real.sqrt_pos.mpr htimeM)).mpr
    have H := mul_le_mul_of_nonneg_left hsqrt (by positivity : 0 ≤ 2*B)
    field_simp [hB.ne'] at H
    linarith only [H]
  have hgap : B*w N ≤ q m-q N := by
    have h₁ := (hJ m hmJ).1
    have h₂ := (hJ N hNJ).2
    change b*w m ≤ q m at h₁
    change q N ≤ B*w N at h₂
    linarith only [hwratio,h₁,h₂]
  have hmin : ((m : ℝ)+2)*B*w N ≤ S := by
    have hs : S = ∑ i ∈ Finset.range N, ((i : ℝ)+2)*(q i-q (i+1)) := by
      unfold S
      rw [hsum,← sum_weighted_successive_drops]
    rw [hs]
    calc
      _ ≤ ((m : ℝ)+2)*(q m-q N) := by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hgap (by positivity : 0 ≤ (m : ℝ)+2)
      _ = ∑ i ∈ Finset.Ico m N, ((m : ℝ)+2)*(q i-q (i+1)) := by
        rw [← Finset.mul_sum]
        have he : (∑ i ∈ Finset.Ico m N, (q i-q (i+1))) =
            ∑ i ∈ Finset.Ico m N, -(q (i+1)-q i) := Finset.sum_congr rfl fun i _ => (neg_sub ..).symm
        rw [he,Finset.sum_neg_distrib,sum_Ico_slope_differences q hmN.le,neg_sub]
      _ ≤ ∑ i ∈ Finset.Ico m N, ((i : ℝ)+2)*(q i-q (i+1)) :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
          (by have := (Nat.cast_le (α := ℝ)).mpr (Finset.mem_Ico.mp hi).1; linarith) (hdiff i)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2) (fun i _ _ => mul_nonneg (by positivity) (hdiff i))
  have hmlo : ((N : ℝ)+1)/(4*(d : ℝ)) ≤ (m : ℝ)+2 := by
    have hh : N < (m+1)*d := (Nat.div_lt_iff_lt_mul (by omega : 0 < d)).mp (Nat.lt_succ_self _)
    have H := (Nat.cast_lt (α := ℝ)).mpr hh
    push_cast at H
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [H,hd0,show 1 ≤ (d : ℝ) by exact_mod_cast hd.le,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hd0.le]
  have hwN : (1/3 : ℝ) ≤ (N : ℝ)*w N := by
    have tupper : time a N ≤ 2*timeModel N := ((div_lt_iff₀ (timeModel_pos N)).mp htN).le
    have h₈' : (8 : ℝ) ≤ N := by exact_mod_cast h₈
    have Hln := Real.log_le_sub_one_of_pos (by positivity : 0 < (N : ℝ)+8)
    have Hm : timeModel N ≤ 4*((N : ℝ)^2) := by
      unfold timeModel
      have H := mul_le_mul (show (N : ℝ)+8 ≤ 2*N by linarith)
        (show Real.log ((N : ℝ)+8) ≤ 2*N by linarith)
        (Real.log_pos (by linarith : 1 < (N : ℝ)+8)).le (by positivity)
      linarith only [H,show (2*(N : ℝ))*(2*N) = 4*(N : ℝ)^2 by ring]
    have hsqrt : Real.sqrt (time a N) ≤ 3*(N : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 3*(N : ℝ))]
      exact Real.sqrt_le_sqrt (by nlinarith only [tupper,Hm,sq_nonneg (N : ℝ)])
    dsimp only [w]
    rw [exp_neg_half_log_time ha,← div_eq_mul_inv]
    apply (le_div_iff₀ (Real.sqrt_pos.mpr htime)).mpr
    linarith only [hsqrt]
  have hsupper : S ≤ M*((N : ℝ)*w N) := by
    unfold S
    rw [hsum]
    have Hprefix : (∑ i ∈ Finset.range J, q i) ≤ P :=
      Finset.sum_le_sum fun i _ => le_abs_self _
    have Htail : (∑ i ∈ Finset.Ico J N, q i) ≤ B*(A*((N : ℝ)*w N)) := by
      calc
        _ ≤ ∑ i ∈ Finset.Ico J N, B*w i := Finset.sum_le_sum fun i hi =>
          (hJ i (Finset.mem_Ico.mp hi).1).2
        _ ≤ ∑ i ∈ Finset.range N, B*w i :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2)
            (fun i _ _ => mul_nonneg hB.le (hw i).le)
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left hSN hB.le
    rw [← Finset.sum_range_add_sum_Ico _ hNJ]
    have H₁ := mul_le_mul_of_nonneg_left hwN (show 0 ≤ 3*(P+|q 0|) by positivity)
    have H₂ := mul_nonneg (show 0 ≤ (N : ℝ)+1 by positivity) Hq.le
    unfold M
    linarith only [Hprefix,Htail,H₁,H₂,le_abs_self (q 0),
      show 3*(P+|q 0|)*(1/3)=P+|q 0| by ring,
      show (3*(P+|q 0|)+A*B)*((N : ℝ)*w N) =
        3*(P+|q 0|)*((N : ℝ)*w N)+B*(A*((N : ℝ)*w N)) by ring]
  unfold prefixMean
  rw [Nat.cast_succ]
  change B/(4*(d : ℝ))*w N ≤ ((N : ℝ)+1)⁻¹*S ∧ ((N : ℝ)+1)⁻¹*S ≤ M*w N
  rw [mul_comm _ S,← div_eq_mul_inv]
  constructor
  · apply (le_div_iff₀ (by positivity)).mpr
    have HH := mul_le_mul_of_nonneg_right hmlo (mul_nonneg hB.le (hw N).le)
    exact (show B/(4*(d : ℝ))*w N*((N : ℝ)+1) ≤ _ by
      convert HH using 1 <;> ring).trans hmin
  · apply (div_le_iff₀ (by positivity)).mpr
    exact hsupper.trans (by nlinarith only [mul_nonneg hM.le (hw N).le])

end
end PaperIII
