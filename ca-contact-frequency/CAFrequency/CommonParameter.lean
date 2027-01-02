module

public import CAFrequency.Results
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

open FixedLevelFaithful

namespace CAFrequency

noncomputable section

/-- Consecutive actual CA states maximize at a common parameter. At the
intersection of their affine log objectives, a better global maximizer
would have to be strictly between the two states. -/
theorem adjacent_ca_common_parameter {a : ℕ → ℕ} (ha : CATailEnumeration a) (i : ℕ) :
    ∃ ε : ℝ, GlobalCAMax ε (a i) ∧ GlobalCAMax ε (a (i + 1)) := by
  let u := a i
  let v := a (i + 1)
  have huv : u < v := ha.strictMono (Nat.lt_succ_self i)
  obtain ⟨l, hl⟩ := (tail_state_allowed ha i).1
  obtain ⟨r, hr⟩ := (tail_state_allowed ha (i + 1)).1
  change GlobalCAMax l u at hl
  change GlobalCAMax r v at hr
  let d := Real.log (v : ℝ) - Real.log (u : ℝ)
  have hlog : Real.log (u : ℝ) < Real.log (v : ℝ) :=
    Real.log_lt_log (by exact_mod_cast hl.1) (by exact_mod_cast huv)
  have hd : 0 < d := sub_pos.mpr hlog
  let ε := (Real.log (rho v) - Real.log (rho u)) / d
  have hε : r ≤ ε ∧ ε ≤ l := by
    constructor
    · apply (le_div_iff₀ hd).mpr
      dsimp [d]
      linarith only [global_log_optimality hr hl.1,
        show r * (Real.log (v : ℝ) - Real.log (u : ℝ)) =
          r * Real.log (v : ℝ) - r * Real.log (u : ℝ) by ring]
    · apply (div_le_iff₀ hd).mpr
      dsimp [d]
      linarith only [global_log_optimality hl hr.1,
        show l * (Real.log (v : ℝ) - Real.log (u : ℝ)) =
          l * Real.log (v : ℝ) - l * Real.log (u : ℝ) by ring]
  have hepos : 0 < ε := hr.2.1.trans_le hε.1
  let f (n : ℕ) := Real.log (rho n) - ε * Real.log (n : ℝ)
  have heq : f v = f u := by
    have hh : ε * d = Real.log (rho v) - Real.log (rho u) :=
      div_mul_cancel₀ _ hd.ne'
    dsimp [d] at hh
    dsimp [f]
    calc
      _ = Real.log (rho v) - ε * d - ε * Real.log (u : ℝ) := by dsimp [d]; ring
      _ = _ := by rw [hh]; ring
  have hleft (n : ℕ) (hn : 0 < n) (hnu : n ≤ u) : f n ≤ f u := by
    have hln := Real.log_le_log (by exact_mod_cast hn) (show (n : ℝ) ≤ u by exact_mod_cast hnu)
    dsimp [f]
    nlinarith only [global_log_optimality hl hn, mul_nonneg (sub_nonneg.mpr hε.2) (sub_nonneg.mpr hln)]
  have hright (n : ℕ) (hn : 0 < n) (hvn : v ≤ n) : f n ≤ f v := by
    have hln := Real.log_le_log (by exact_mod_cast hr.1) (show (v : ℝ) ≤ n by exact_mod_cast hvn)
    dsimp [f]
    nlinarith only [global_log_optimality hr hn, mul_nonneg (sub_nonneg.mpr hε.1) (sub_nonneg.mpr hln)]
  obtain ⟨n, hn⟩ := exists_globalCAMax hepos
  have hbest : f n ≤ f u := by
    by_cases hnu : n ≤ u
    · exact hleft n hn.1 hnu
    by_cases hvn : v ≤ n
    · rw [← heq]
      exact hright n hn.1 hvn
    have hN : D n := ⟨⟨ε, hn⟩, (tail_state_allowed ha i).2.trans (by omega)⟩
    obtain ⟨j, rfl⟩ := (ha.complete _).mp hN
    have hl' : i < j := ha.strictMono.lt_iff_lt.mp (by omega : u < a j)
    have hr' : j < i + 1 := ha.strictMono.lt_iff_lt.mp (by omega : a j < v)
    omega
  refine ⟨ε, ⟨hl.1, hepos, ?_⟩, ⟨hr.1, hepos, ?_⟩⟩
  · intro m hm
    apply (Real.log_le_log_iff (caObjective_pos hm ε) (caObjective_pos hl.1 ε)).mp
    rw [log_caObjective hm, log_caObjective hl.1]
    exact (show f m ≤ f n from global_log_optimality hn hm).trans hbest
  · intro m hm
    apply (Real.log_le_log_iff (caObjective_pos hm ε) (caObjective_pos hr.1 ε)).mp
    rw [log_caObjective hm, log_caObjective hr.1]
    change f m ≤ f v
    rw [heq]
    exact (show f m ≤ f n from global_log_optimality hn hm).trans hbest

theorem firstCritical_surjective_positive {ε : ℝ} (he : 0 < ε) :
    ∃ z : ℝ, 1 < z ∧ firstCritical z = ε := by
  let f (x : ℝ) := Real.log (1 + x⁻¹) - ε * Real.log x
  let A := Real.log (3 / 2 : ℝ)
  have hA : 0 < A := Real.log_pos (by norm_num)
  let lo := 1 + min 1 (A / (2 * ε))
  let hi := Real.exp (1 + ε⁻¹)
  have hlo : 1 < lo := by dsimp [lo]; have := lt_min zero_lt_one (div_pos hA (by positivity : 0 < 2 * ε)); linarith
  have hlo2 : lo ≤ 2 := by dsimp [lo]; have := min_le_left (1 : ℝ) (A / (2 * ε)); linarith
  have hhi : 1 < hi := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by positivity)
  have hlo0 : 0 < lo := by linarith
  have hhi0 : 0 < hi := by linarith
  have hfl : 0 < f lo := by
    have hnum : A ≤ Real.log (1 + lo⁻¹) := by
      apply Real.log_le_log (by norm_num)
      have hh : (2 : ℝ)⁻¹ ≤ lo⁻¹ := (inv_le_inv₀ (by norm_num) hlo0).mpr hlo2
      linarith
    have hs : Real.log lo ≤ A / (2 * ε) := by
      have hh := min_le_right (1 : ℝ) (A / (2 * ε))
      linarith only [Real.log_le_sub_one_of_pos hlo0, hh,
        show lo - 1 = min 1 (A / (2 * ε)) by dsimp [lo]; ring]
    have hh := (le_div_iff₀ (show 0 < 2 * ε by positivity)).mp hs
    dsimp [f]
    nlinarith only [hh, hnum, hA]
  have hfr : f hi < 0 := by
    have hnum : Real.log (1 + hi⁻¹) < 1 := by
      have hk := Real.log_le_sub_one_of_pos (show 0 < 1 + hi⁻¹ by positivity)
      have hh : hi⁻¹ < 1 := (inv_lt_one₀ hhi0).mpr hhi
      linarith only [hk, hh]
    have hlog : Real.log hi = 1 + ε⁻¹ := Real.log_exp _
    have hh : ε * Real.log hi = ε + 1 := by rw [hlog, mul_add, mul_one, mul_inv_cancel₀ he.ne']
    dsimp [f]
    linarith only [hnum, hh, he]
  have hab : lo ≤ hi := by
    by_contra! hh
    have hhlog := Real.log_le_log hhi0 hh.le
    have hnum : Real.log (1 + lo⁻¹) ≤ Real.log (1 + hi⁻¹) := by
      apply Real.log_le_log (by positivity)
      linarith only [(inv_le_inv₀ hlo0 hhi0).mpr hh.le]
    have hc := mul_le_mul_of_nonneg_left hhlog he.le
    dsimp [f] at hfl hfr
    linarith only [hfl, hfr, hnum, hc]
  have hcont : ContinuousOn f (Set.Icc lo hi) := by
    intro z hz
    have hz1 : 1 < z := hlo.trans_le hz.1
    have hz0 : 0 < z := by linarith
    have harg : 0 < 1 + z⁻¹ := by positivity
    have _h : ContinuousAt (fun x : ℝ => 1 + x⁻¹) z :=
      continuousAt_const.add (continuousAt_id.inv₀ hz0.ne')
    have hlog : ContinuousAt Real.log z := Real.continuousAt_log hz0.ne'
    exact ((_h.log harg.ne').sub (continuousAt_const.mul hlog)).continuousWithinAt
  obtain ⟨z, hz, hzero⟩ := intermediate_value_Icc' hab hcont (show 0 ∈ Set.Icc (f hi) (f lo) from
    ⟨hfr.le, hfl.le⟩)
  have hz1 := hlo.trans_le hz.1
  refine ⟨z, hz1, ?_⟩
  unfold firstCritical
  rw [one_div]
  apply (div_eq_iff (Real.log_pos hz1).ne').mpr
  dsimp [f] at hzero
  linarith only [hzero]

/-- Existence of monotone shared threshold coordinates on the full CA tail. -/
theorem ca_threshold_coordinates_exist {a : ℕ → ℕ} (ha : CATailEnumeration a) :
    ∃ z : ℕ → ℝ, SharedThresholdCoordinates a z := by
  choose ε hε using adjacent_ca_common_parameter ha
  have hroot i := firstCritical_surjective_positive (hε i).1.2.1
  choose z hz hval using hroot
  refine ⟨z, monotone_nat_of_le_succ (fun i => ?_), hz, fun i => ?_⟩
  · have hanti : ε (i + 1) ≤ ε i :=
      ca_parameter_antitone_all_ties (ha.strictMono (show i < i + 1 + 1 by omega))
        (hε i).1 (hε (i + 1)).2
    by_contra! hlt
    have hh := firstCritical_strictAnti (hz (i + 1)) hlt
    rw [hval, hval] at hh
    exact (not_lt_of_ge hanti) hh
  · rw [hval]
    exact hε i

theorem ca_threshold_log_increment {a : ℕ → ℕ} {z : ℕ → ℝ}
    (hz : SharedThresholdCoordinates a z) (i : ℕ) :
    Real.log (rho (a (i+1))) - Real.log (rho (a i)) =
      firstCritical (z i) * (Real.log (a (i+1) : ℝ) - Real.log (a i : ℝ)) := by
  obtain ⟨h₁, h₂⟩ := hz.2.2 i
  have hleft := global_log_optimality h₁ h₂.1
  have hright := global_log_optimality h₂ h₁.1
  linarith only [hleft, hright, show
    firstCritical (z i) * (Real.log (a (i+1) : ℝ) - Real.log (a i : ℝ)) =
    firstCritical (z i) * Real.log (a (i+1) : ℝ) -
    firstCritical (z i) * Real.log (a i : ℝ) by ring]

end
end CAFrequency
