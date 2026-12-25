import PaperIII.ShortJumps
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The sharper exceptional-edge count in Lemma 1. Second powers use
prime counting at the square-root scale. Higher powers use an integer box. -/
open CAFrequency FixedLevelFaithful Filter Set
open scoped Asymptotics Topology
namespace PaperIII
noncomputable section

private theorem eventually_log_le_rpow (C : ℝ) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ x : ℝ in atTop, C*Real.log x ≤ x^r := by
  have H := ((isLittleO_log_rpow_atTop hr).const_mul_left C).def
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [H,eventually_gt_atTop (0 : ℝ)] with x hx hx'
  simp only [one_mul,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hx'.le _)] at hx
  exact (le_abs_self _).trans hx

private theorem square_event_prime_bound {x : ℝ} (hx : 2 ≤ x) {p : ℕ} (hp : Nat.Prime p)
    (hc : firstCritical x ≤ criticalValue p 2) : (p : ℝ) ≤ 2*Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have he := (firstCritical_lower hx).trans (hc.trans (criticalValue_upper_bound hp (by norm_num)))
  have hlp := Real.log_pos hp1
  have hb : (p : ℝ)^2*Real.log p ≤ 2*x*Real.log x :=
    (one_div_le_one_div (by positivity) (mul_pos (pow_pos hp0 _) hlp)).mp he
  by_contra! h
  have h' := (sq_lt_sq₀ (by positivity) hp0.le).mpr h
  have hx' : 4*x < (p : ℝ)^2 := by nlinarith only [h',Real.sq_sqrt hx0.le]
  have hxl : x < (p : ℝ)^2 := by linarith only [hx',hx0]
  have hlog := Real.log_lt_log hx0 hxl
  rw [Real.log_pow] at hlog
  norm_num at hlog
  have hcontra := mul_lt_mul_of_pos_left (show Real.log x/2 < Real.log p by linarith) (pow_pos hp0 2)
  nlinarith only [hcontra,hb,mul_lt_mul_of_pos_right hx' hL]

private theorem higherCriticalPairs_card_le_split :
    ∀ᶠ x : ℝ in atTop, ((higherCriticalPairs x).card : ℝ) ≤
      ((primesAtMost ⌊2*Real.sqrt x⌋₊).card : ℝ)+4*x^(9/20 : ℝ) := by
  have H := eventually_log_le_rpow (2/Real.log 2) (show (0 : ℝ) < 1/5 by norm_num)
  have HL := eventually_log_le_rpow ((6/5 : ℝ)/Real.log 2) (show (0 : ℝ) < 1/20 by norm_num)
  filter_upwards [H,HL,eventually_ge_atTop (2 : ℝ)] with x hxlog hxlog' hx
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hlog2 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have hbudget : preEventBudget x ≤ x^(6/5 : ℝ) := by
    unfold preEventBudget
    rw [show (2/Real.log 2)*x*Real.log x = ((2/Real.log 2)*Real.log x)*x by ring,
      show (6/5 : ℝ) = 1/5+1 by norm_num,Real.rpow_add_one hx0.ne']
    exact mul_le_mul_of_nonneg_right hxlog hx0.le
  let A := primesAtMost ⌊2*Real.sqrt x⌋₊
  let B := Finset.range (⌊x^(2/5 : ℝ)⌋₊+1)
  let C := Finset.range (⌊x^(1/20 : ℝ)⌋₊+1)
  have hsub : higherCriticalPairs x ⊆ (A.product {2}) ∪ (B.product C) := by
    intro w hw
    obtain ⟨p,b⟩ := w
    obtain ⟨hp,hb,hc⟩ := (mem_higherCriticalPairs_iff hx p b).mp hw
    by_cases h : b = 2
    · subst b
      have hA : p ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (Nat.lt_succ_of_le ((Nat.le_floor_iff (by positivity)).mpr (square_event_prime_bound hx hp hc))),hp⟩
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_product.mpr ⟨hA,Finset.mem_singleton_self _⟩))
    · have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
      have hp1 : 1 ≤ (p : ℝ) := by exact_mod_cast hp.one_lt.le
      have hpw := higher_pair_power_bound hx hp (by omega) hc
      have hp3 := (pow_le_pow_right₀ hp1 (show 3 ≤ b by omega)).trans (hpw.trans hbudget)
      have hpb : (p : ℝ) ≤ x^(2/5 : ℝ) := by
        apply le_of_pow_le_pow_left₀ (show 3 ≠ 0 by norm_num) (by positivity)
        rw [← Real.rpow_natCast (x^(2/5 : ℝ)) 3, ← Real.rpow_mul hx0.le,
          show (2/5 : ℝ)*(3 : ℕ) = 6/5 by norm_num]
        exact hp3
      have h2b : (2 : ℝ)^b ≤ x^(6/5 : ℝ) :=
        ((pow_le_pow_left₀ (by norm_num) (show (2 : ℝ) ≤ p by exact_mod_cast hp.two_le) b).trans hpw).trans hbudget
      have hl := Real.log_le_log (show (0 : ℝ) < (2 : ℝ)^b by positivity) h2b
      rw [Real.log_pow,Real.log_rpow hx0] at hl
      have hbc : (b : ℝ) ≤ x^(1/20 : ℝ) :=
        ((le_div_iff₀ hlog2).mpr hl |>.trans_eq (by ring)).trans hxlog'
      refine Finset.mem_union.mpr (Or.inr (Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,Finset.mem_range.mpr ?_⟩))
      · exact Nat.lt_succ_of_le ((Nat.le_floor_iff (by positivity)).mpr hpb)
      · exact Nat.lt_succ_of_le ((Nat.le_floor_iff (by positivity)).mpr hbc)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  simp only [Finset.product_eq_sprod,Finset.card_product,Finset.card_singleton,mul_one] at hcard
  have hB : (B.card : ℝ) ≤ 2*x^(2/5 : ℝ) := by
    simp only [B,Finset.card_range,Nat.cast_succ]
    linarith only [Nat.floor_le (Real.rpow_nonneg hx0.le (2/5)),
      Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 2/5)]
  have hC : (C.card : ℝ) ≤ 2*x^(1/20 : ℝ) := by
    simp only [C,Finset.card_range,Nat.cast_succ]
    linarith only [Nat.floor_le (Real.rpow_nonneg hx0.le (1/20)),
      Real.one_le_rpow hx1 (by norm_num : (0 : ℝ) ≤ 1/20)]
  have hh : ((higherCriticalPairs x).card : ℝ) ≤ (A.card : ℝ)+(B.card : ℝ)*(C.card : ℝ) := by exact_mod_cast hcard
  refine hh.trans (add_le_add (le_refl (A.card : ℝ))
    ((mul_le_mul hB hC (by positivity) (by positivity)).trans_eq ?_))
  rw [show (2*x^(2/5 : ℝ))*(2*x^(1/20 : ℝ)) = 4*(x^(2/5 : ℝ)*x^(1/20 : ℝ)) by ring,
    ← Real.rpow_add hx0,show (2/5 : ℝ)+1/20=9/20 by norm_num]

theorem higherCriticalPairs_sharp_card_bound (hpnt : PrimeCountingAsymptotic) :
    ∀ᶠ x : ℝ in atTop, ((higherCriticalPairs x).card : ℝ) ≤ 12*Real.sqrt x/Real.log x := by
  have htop : Tendsto (fun x : ℝ => 2*Real.sqrt x) atTop atTop := by
    apply Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
    exact tendsto_atTop.2 fun b => (eventually_ge_atTop ((max b 0)^2)).mono fun x hx =>
      (le_max_left ..).trans ((Real.le_sqrt (le_max_right ..) ((sq_nonneg _).trans hx)).mpr hx)
  have hp := (real_prime_counting_asymptotic hpnt).comp htop
  filter_upwards [higherCriticalPairs_card_le_split,
    hp.eventually (Iio_mem_nhds (show (1 : ℝ) < 2 by norm_num)),eventually_ge_atTop (2 : ℝ),
    eventually_log_le_rpow 1 (show (0 : ℝ) < 1/20 by norm_num)] with x hx hπ hx2 hlog
  have hx0 : 0 < x := by linarith
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hy : 0 < 2*Real.sqrt x := by positivity
  have hLy : Real.log x/2 ≤ Real.log (2*Real.sqrt x) := by
    rw [Real.log_mul (by norm_num) (Real.sqrt_pos.mpr hx0).ne',Real.log_sqrt hx0.le]
    linarith only [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hLy0 : 0 < Real.log (2*Real.sqrt x) := (by positivity : 0 < Real.log x/2).trans_le hLy
  have hπ' : ((primesAtMost ⌊2*Real.sqrt x⌋₊).card : ℝ) ≤ 8*Real.sqrt x/Real.log x := by
    change ((primesAtMost ⌊2*Real.sqrt x⌋₊).card : ℝ)/(2*Real.sqrt x/Real.log (2*Real.sqrt x)) < 2 at hπ
    have hh := (div_lt_iff₀ (div_pos hy hLy0)).mp hπ
    refine hh.le.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hy.le (by positivity : 0 < Real.log x/2) hLy) (by norm_num) |>.trans_eq ?_)
    ring
  have hc : x^(9/20 : ℝ) ≤ Real.sqrt x/Real.log x := by
    apply (le_div_iff₀ hL).mpr
    calc
      _ ≤ x^(9/20 : ℝ)*x^(1/20 : ℝ) :=
        mul_le_mul_of_nonneg_left (by simpa using hlog) (by positivity)
      _ = _ := by rw [← Real.rpow_add hx0,Real.sqrt_eq_rpow,show (9/20 : ℝ)+1/20=1/2 by norm_num]
  exact hx.trans ((add_le_add hπ' (mul_le_mul_of_nonneg_left hc (by norm_num))).trans_eq (by ring))

theorem ca_exceptional_edges_sharp_bound {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ} {B : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hB : ClassicalCAMaxMultiplicityBound B) (hsc : CAThresholdScales a z γ)
    (hpnt : PrimeCountingAsymptotic) :
    ∀ᶠ N in atTop, ((exceptionalCAEdges a N).card : ℝ) ≤
      (12*B)*Real.sqrt (z N)/Real.log (z N) := by
  have htop := tendsto_threshold_atTop hz hsc
  filter_upwards [htop.eventually (higherCriticalPairs_sharp_card_bound hpnt),
    htop.eventually_ge_atTop 2] with N h hN
  have hc : ((exceptionalCAEdges a N).card : ℝ) ≤ ((higherCriticalPairs (z N)).card : ℝ)*B := by
    exact_mod_cast exceptionalCAEdges_card_le ha hz hB N hN
  exact hc.trans ((mul_le_mul_of_nonneg_right h (Nat.cast_nonneg B)).trans_eq (by ring))

end
end PaperIII
