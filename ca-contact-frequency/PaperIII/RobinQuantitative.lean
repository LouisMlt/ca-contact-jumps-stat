import PaperIII.RobinHull
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-! The supporting-chord and limiting midpoint steps in Theorem 5. -/
open CAFrequency Filter Set
open scoped Topology
namespace PaperIII
noncomputable section

def robinDeficit (k : ℕ) (γ : ℝ) (a : ℕ → ℕ) (i : ℕ) : ℝ :=
  (Real.exp γ)^k*abscissa (robinPower k) a i-caY k a i

theorem robin_deficit_ge_chord_of_adjacent_contacts {a : ℕ → ℕ} (ha : CATailEnumeration a)
    {k : ℕ} (hk : 0 < k) (γ : ℝ) {l r : ℕ}
    (hface : AdjacentContacts (abscissa (robinPower k) a) (caY k a) l r) (m : ℕ) :
    let x := abscissa (robinPower k) a
    let θ := (x m-x l)/(x r-x l)
    (1-θ)*robinDeficit k γ a l+θ*robinDeficit k γ a r ≤ robinDeficit k γ a m := by
  let x := abscissa (robinPower k) a
  let y := caY k a
  let A := (Real.exp γ)^k
  let θ := (x m-x l)/(x r-x l)
  have hx := abscissa_strict ha (robinPower_regular hk)
  have hs := (adjacent_chord_supports hx hface).2 m
  have hw : x r-x l ≠ 0 := (sub_pos.mpr (hx hface.1)).ne'
  change y m ≤ y l+(x m-x l)*((y r-y l)/(x r-x l)) at hs
  change (1-θ)*(A*x l-y l)+θ*(A*x r-y r) ≤ A*x m-y m
  have hx' : θ*(x r-x l) = x m-x l := div_mul_cancel₀ _ hw
  have hy' : (x m-x l)*((y r-y l)/(x r-x l)) = θ*(y r-y l) := by
    unfold θ
    ring
  rw [hy'] at hs
  nlinarith only [hs,congrArg (fun u => A*u) hx']

theorem robin_support_deficit_slope_bounds {a : ℕ → ℕ} (ha : CATailEnumeration a)
    {k : ℕ} (hk : 0 < k) (γ : ℝ) {s : ℝ} {l m r : ℕ} (hl : l < m) (hr : m < r)
    (hs : Supports (abscissa (robinPower k) a) (caY k a) m s) :
    let x := abscissa (robinPower k) a
    (robinDeficit k γ a m-robinDeficit k γ a r)/(x r-x m) ≤ s-(Real.exp γ)^k ∧
      s-(Real.exp γ)^k ≤ (robinDeficit k γ a l-robinDeficit k γ a m)/(x m-x l) := by
  let x := abscissa (robinPower k) a
  let y := caY k a
  have hx := abscissa_strict ha (robinPower_regular hk)
  dsimp only
  constructor
  · apply (div_le_iff₀ (sub_pos.mpr (hx hr))).mpr
    have H := hs.2 r
    change y r ≤ y m+(x r-x m)*s at H
    unfold robinDeficit
    change (Real.exp γ)^k*x m-y m-((Real.exp γ)^k*x r-y r) ≤
      (s-(Real.exp γ)^k)*(x r-x m)
    nlinarith only [H]
  · apply (le_div_iff₀ (sub_pos.mpr (hx hl))).mpr
    have H := hs.2 l
    change y l ≤ y m+(x l-x m)*s at H
    unfold robinDeficit
    change (s-(Real.exp γ)^k)*(x m-x l) ≤
      (Real.exp γ)^k*x l-y l-((Real.exp γ)^k*x m-y m)
    nlinarith only [H]

theorem robin_gap_bound_of_midpoint_inequality {c₁ c₂ r : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂)
    (hr : 0 ≤ r) (h : c₁*(1+Real.exp (-r/2))/2 ≤ c₂*Real.exp (-r/4)) :
    r ≤ 4*Real.arcosh (c₂/c₁) := by
  have he := mul_le_mul_of_nonneg_right h (Real.exp_nonneg (r/4))
  have h₁ : Real.exp (-r/4)*Real.exp (r/4) = 1 := by rw [← Real.exp_add,show -r/4+r/4=0 by ring,Real.exp_zero]
  have h₂ : Real.exp (-r/2)*Real.exp (r/4) = Real.exp (-r/4) := by rw [← Real.exp_add,show -r/2+r/4= -r/4 by ring]
  have hc : 1 ≤ c₂/c₁ := (le_div_iff₀ hc₁).mpr (by simpa using hc₂)
  have hh : Real.cosh (r/4) ≤ c₂/c₁ := by
    apply (le_div_iff₀ hc₁).mpr
    rw [Real.cosh_eq]
    calc
      _ = (c₁*(1+Real.exp (-r/2))/2)*Real.exp (r/4) := by
        calc
          _ = c₁*(Real.exp (r/4)+Real.exp (-r/2)*Real.exp (r/4))/2 := by rw [h₂]; ring
          _ = _ := by ring
      _ ≤ c₂ := he.trans_eq (by rw [mul_assoc,h₁,mul_one])
  have H := (Real.cosh_strictMonoOn.le_iff_le (show r/4 ∈ Ici (0 : ℝ) by exact div_nonneg hr (by norm_num))
    (show Real.arcosh (c₂/c₁) ∈ Ici (0 : ℝ) from Real.arcosh_nonneg hc)).mp
    (hh.trans_eq (Real.cosh_arcosh hc).symm)
  linarith only [H]

/-- Passing to the limiting midpoint inequality does not require the
individual normalized deficits to converge. -/
theorem robin_gap_bound_of_normalized_midpoints {ι : Type*} {l : Filter ι} [l.NeBot]
    {r θ M e : ι → ℝ} {R c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : c₁ ≤ c₂) (hR : 0 ≤ R)
    (hr : Tendsto r l (𝓝 R)) (hθ : Tendsto θ l (𝓝 (1/2)))
    (hM : Tendsto M l (𝓝 (R/2))) (he : Tendsto e l (𝓝 0))
    (h : ∀ᶠ i in l, (1-θ i)*(c₁-e i)+θ i*((c₁-e i)*Real.exp (-r i/2)) ≤
      (c₂+e i)*Real.exp (-M i/2)) :
    R ≤ 4*Real.arcosh (c₂/c₁) := by
  have hleft := ((hθ.const_sub 1).mul (he.const_sub c₁)).add
    (hθ.mul ((he.const_sub c₁).mul
      (Real.continuous_exp.continuousAt.tendsto.comp (hr.neg.div_const 2))))
  have hright := (he.const_add c₂).mul
    (Real.continuous_exp.continuousAt.tendsto.comp (hM.neg.div_const 2))
  have H := le_of_tendsto_of_tendsto hleft hright h
  simp only [sub_zero,add_zero] at H
  apply robin_gap_bound_of_midpoint_inequality hc₁ hc₂ hR
  rw [show -(R/2)/2 = -R/4 by ring] at H
  linarith only [H]

end
end PaperIII
