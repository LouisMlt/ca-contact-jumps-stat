import PaperIII.Curvature
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! The three comparison coordinates in Paper III §3 and Corollary 2. -/
open Filter CAFrequency
open scoped Topology
namespace PaperIII
noncomputable section

def expPower (a β u : ℝ) : ℝ := Real.exp (a*u^β)
def arithmeticPower (a β t : ℝ) : ℝ := expPower a β (Real.log t)
def arithmeticLogPower (a η t : ℝ) : ℝ := expPower a η (Real.log (Real.log t))
def robinPower (k : ℕ) (t : ℝ) : ℝ := Real.log t ^ k

theorem log_gt_one_on_tail {t : ℝ} (ht : start ≤ t) : 1 < Real.log t := by
  have H : Real.exp 3 < 55440 := by
    rw [show (3 : ℝ) = 1+1+1 by norm_num, Real.exp_add, Real.exp_add]
    have he : Real.exp 1 * Real.exp 1 * Real.exp 1 ≤ 3*3*3 := by
      gcongr <;> exact Real.exp_one_lt_three.le
    linarith
  have h3 : 3 < start := (Real.lt_log_iff_exp_lt (by norm_num)).mpr H
  exact (Real.lt_log_iff_exp_lt (start_pos.trans_le ht)).mpr
    (Real.exp_one_lt_three.trans (h3.trans_le ht))

private theorem expPower_hasDerivAt (a β : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (expPower a β) (Real.exp (a*u^β) * (a*β*u^(β-1))) u := by
  convert ((Real.hasDerivAt_rpow_const (p := β) (Or.inl hu.ne')).const_mul a).exp using 1
  · rfl
  · ring

private theorem expPower_smooth (a β : ℝ) {u : ℝ} (hu : 0 < u) :
    ContDiffAt ℝ 2 (expPower a β) u := by
  have H : ContDiffAt ℝ 2 (fun x : ℝ => x^β) u := Real.contDiffAt_rpow_const_of_ne hu.ne'
  exact (contDiffAt_const.mul H).exp

private theorem expPower_deriv_pos {a β u : ℝ} (ha : 0 < a) (hβ : 0 < β) (hu : 0 < u) :
    0 < deriv (expPower a β) u := by
  rw [(expPower_hasDerivAt a β hu).deriv]
  exact mul_pos (Real.exp_pos _) (mul_pos (mul_pos ha hβ) (Real.rpow_pos_of_pos hu _))

private theorem expPower_logDeriv_hasDerivAt {a β u : ℝ} (ha : 0 < a) (hβ : 0 < β) (hu : 0 < u) :
    HasDerivAt (fun v => Real.log (deriv (expPower a β) v))
      (a*β*u^(β-1)+(β-1)/u) u := by
  have hp := (Real.hasDerivAt_rpow_const (p := β) (Or.inl hu.ne')).const_mul a
  have h := (hp.add_const (Real.log (a*β))).add ((Real.hasDerivAt_log hu.ne').const_mul (β-1))
  have h' : HasDerivAt (fun v => a*v^β + Real.log (a*β) + (β-1)*Real.log v)
      (a*β*u^(β-1)+(β-1)/u) u := by
    convert h using 1 <;> ring
  apply h'.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hu] with v hv
  rw [(expPower_hasDerivAt a β hv).deriv, Real.log_mul (Real.exp_ne_zero _)
      (mul_pos (mul_pos ha hβ) (Real.rpow_pos_of_pos hv _)).ne',
    Real.log_exp, Real.log_mul (mul_pos ha hβ).ne' (Real.rpow_pos_of_pos hv _).ne',
    Real.log_rpow hv]
  ring

private theorem logDeriv_comp_log {F : ℝ → ℝ} {x d : ℝ} (hx : 0 < x)
    (hpos : ∀ᶠ u in 𝓝 (Real.log x), 0 < deriv F u)
    (hD : HasDerivAt (fun u => Real.log (deriv F u)) d (Real.log x)) :
    HasDerivAt (fun t => Real.log (deriv (fun w => F (Real.log w)) t)) ((d-1)/x) x := by
  have hd := Real.hasDerivAt_log hx.ne'
  have H := (hD.comp x hd).sub hd
  have H' : HasDerivAt (fun t => Real.log (deriv F (Real.log t)) - Real.log t) ((d-1)/x) x := by
    convert H using 1
    · funext y
      rfl
    · rw [sub_div, div_eq_mul_inv, one_div]
  refine H'.congr_of_eventuallyEq ?_
  filter_upwards [hd.continuousAt.tendsto.eventually hpos, Ioi_mem_nhds hx] with t hp ht
  have hF := (differentiableAt_of_deriv_ne_zero hp.ne').hasDerivAt
  have h := (hF.comp t (Real.hasDerivAt_log ht.ne')).deriv
  change deriv (fun w => F (Real.log w)) t = _ at h
  rw [h, Real.log_mul hp.ne' (inv_pos.mpr ht).ne', Real.log_inv]
  ring

private theorem regular_comp_log {F : ℝ → ℝ}
    (hF : ∀ u > 1, ContDiffAt ℝ 2 F u) (hp : ∀ u > 1, 0 < deriv F u) :
    Regular (fun t => F (Real.log t)) := by
  refine ⟨?_,?_⟩
  · intro t ht
    have H := (hF _ (log_gt_one_on_tail ht)).comp t
      (Real.contDiffAt_log.mpr (start_pos.trans_le ht).ne')
    exact H.contDiffWithinAt
  · intro t ht
    have hp' := hp _ (log_gt_one_on_tail ht.le)
    have h := ((differentiableAt_of_deriv_ne_zero hp'.ne').hasDerivAt.comp t
      (Real.hasDerivAt_log (start_pos.trans ht).ne')).deriv
    change deriv (fun w => F (Real.log w)) t = _ at h
    rw [h]
    exact mul_pos hp' (inv_pos.mpr (start_pos.trans ht))

theorem arithmeticPower_regular {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) :
    Regular (arithmeticPower a β) :=
  regular_comp_log (fun _ h => expPower_smooth a β (zero_lt_one.trans h))
    (fun _ h => expPower_deriv_pos ha hβ (zero_lt_one.trans h))

theorem arithmeticLogPower_regular {a η : ℝ} (ha : 0 < a) (hη : 0 < η) :
    Regular (arithmeticLogPower a η) := by
  apply regular_comp_log (F := fun u => expPower a η (Real.log u))
  · intro u hu
    exact (expPower_smooth a η (Real.log_pos hu)).comp u
      (Real.contDiffAt_log.mpr (zero_lt_one.trans hu).ne')
  · intro u hu
    have h := ((expPower_hasDerivAt a η (Real.log_pos hu)).comp u
      (Real.hasDerivAt_log (zero_lt_one.trans hu).ne')).deriv
    change deriv (fun w => expPower a η (Real.log w)) u = _ at h
    rw [h]
    exact mul_pos (mul_pos (Real.exp_pos _) (mul_pos (mul_pos ha hη)
      (Real.rpow_pos_of_pos (Real.log_pos hu) _))) (inv_pos.mpr (zero_lt_one.trans hu))

theorem robinPower_regular {k : ℕ} (hk : 0 < k) : Regular (robinPower k) := by
  apply regular_comp_log (F := fun u : ℝ => u^k)
  · intro u _
    exact contDiffAt_id.pow k
  · intro u hu
    have H := ((hasDerivAt_id u).pow k).deriv
    change deriv (fun x : ℝ => x^k) u = _ at H
    rw [H]
    simp only [id_eq, mul_one]
    exact mul_pos (Nat.cast_pos.mpr hk) (pow_pos (zero_lt_one.trans hu) _)

private theorem curvature_from_logDeriv {f : ℝ → ℝ} (hf : Regular f) {t d : ℝ}
    (ht : start < t) (hd : HasDerivAt (fun s => Real.log (deriv f s)) d t) :
    curvature f t = -t*d := by
  have h := (hf.logD ht).deriv.symm.trans hd.deriv
  unfold curvature
  rw [mul_div_assoc, h]

theorem curvature_arithmeticPower {a β t : ℝ} (ha : 0 < a) (hβ : 0 < β) (ht : start < t) :
    curvature (arithmeticPower a β) t =
      1 - a*β*(Real.log t)^(β-1) + (1-β)/Real.log t := by
  have hu := zero_lt_one.trans (log_gt_one_on_tail ht.le)
  have hp : ∀ᶠ u in 𝓝 (Real.log t), 0 < deriv (expPower a β) u :=
    Eventually.mono (Ioi_mem_nhds hu) (fun u hu => expPower_deriv_pos ha hβ hu)
  have h := logDeriv_comp_log (start_pos.trans ht) hp (expPower_logDeriv_hasDerivAt ha hβ hu)
  rw [curvature_from_logDeriv (arithmeticPower_regular ha hβ) ht h]
  field_simp [(start_pos.trans ht).ne', (zero_lt_one.trans (log_gt_one_on_tail ht.le)).ne']
  ring

theorem curvature_arithmeticLogPower {a η t : ℝ} (ha : 0 < a) (hη : 0 < η) (ht : start < t) :
    curvature (arithmeticLogPower a η) t =
      1 + (1 - a*η*(Real.log (Real.log t))^(η-1) - (η-1)/Real.log (Real.log t))/Real.log t := by
  have hu := log_gt_one_on_tail ht.le
  have hp : ∀ᶠ x in 𝓝 (Real.log (Real.log t)), 0 < deriv (expPower a η) x :=
    Eventually.mono (Ioi_mem_nhds (Real.log_pos hu)) (fun x hx => expPower_deriv_pos ha hη hx)
  have h₁ := logDeriv_comp_log (zero_lt_one.trans hu) hp
    (expPower_logDeriv_hasDerivAt ha hη (Real.log_pos hu))
  have hp' : ∀ᶠ x in 𝓝 (Real.log t), 0 < deriv (fun u => expPower a η (Real.log u)) x := by
    filter_upwards [Ioi_mem_nhds hu] with x hx
    have h := ((expPower_hasDerivAt a η (Real.log_pos hx)).comp x
      (Real.hasDerivAt_log (zero_lt_one.trans hx).ne')).deriv
    change deriv (fun w => expPower a η (Real.log w)) x = _ at h
    rw [h]
    exact mul_pos (mul_pos (Real.exp_pos _) (mul_pos (mul_pos ha hη)
      (Real.rpow_pos_of_pos (Real.log_pos hx) _))) (inv_pos.mpr (zero_lt_one.trans hx))
  have h₂ := logDeriv_comp_log (start_pos.trans ht) hp' h₁
  rw [curvature_from_logDeriv (arithmeticLogPower_regular ha hη) ht h₂]
  field_simp [(start_pos.trans ht).ne', (zero_lt_one.trans hu).ne', (Real.log_pos hu).ne']
  ring

theorem curvature_robinPower {k : ℕ} {t : ℝ} (hk : 0 < k) (ht : start < t) :
    curvature (robinPower k) t = 1 - ((k : ℝ)-1)/Real.log t := by
  have hu := zero_lt_one.trans (log_gt_one_on_tail ht.le)
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hp (x : ℝ) (hx : 0 < x) : 0 < deriv (fun u : ℝ => u^k) x := by
    have H := ((hasDerivAt_id x).pow k).deriv
    change deriv (fun x : ℝ => x^k) x = _ at H
    rw [H]
    simpa only [id_eq, mul_one] using mul_pos hk0 (pow_pos hx (k-1))
  have h : HasDerivAt (fun u => Real.log (deriv (fun w : ℝ => w^k) u))
      (((k : ℝ)-1)/Real.log t) (Real.log t) := by
    have H := (((Real.hasDerivAt_log hu.ne').const_mul ((k : ℝ)-1)).const_add (Real.log k))
    have H' : HasDerivAt (fun u => Real.log k + ((k : ℝ)-1)*Real.log u)
        (((k : ℝ)-1)/Real.log t) (Real.log t) := by
      convert H using 1
      rw [div_eq_mul_inv]
    refine H'.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hu] with u hu'
    have Hd := ((hasDerivAt_id u).pow k).deriv
    change deriv (fun x : ℝ => x^k) u = _ at Hd
    rw [Hd]
    simp only [id_eq, mul_one]
    rw [Real.log_mul hk0.ne' (pow_pos hu' _).ne', Real.log_pow,
      Nat.cast_sub (Nat.succ_le_of_lt hk), Nat.cast_one]
  have H := logDeriv_comp_log (start_pos.trans ht) (Eventually.mono (Ioi_mem_nhds hu) hp) h
  rw [curvature_from_logDeriv (robinPower_regular hk) ht H]
  field_simp [(start_pos.trans ht).ne', hu.ne']
  ring

private theorem log_rpow_div_atTop (p : ℝ) :
    Tendsto (fun u : ℝ => (Real.log u)^p / u) atTop (𝓝 0) := by
  have H := isLittleO_log_rpow_rpow_atTop p (s := 1) zero_lt_one
  simp only [Real.rpow_one] at H
  exact (Asymptotics.isLittleO_iff_tendsto' (eventually_gt_atTop (0 : ℝ) |>.mono
    fun _ hu h => (hu.ne' h).elim)).mp H

theorem tendsto_curvature_arithmeticPower {a β : ℝ} (ha : 0 < a) (hβ : 0 < β) (hβ1 : β < 1) :
    Tendsto (curvature (arithmeticPower a β)) atTop (𝓝 1) := by
  have h₁ := (tendsto_rpow_neg_atTop (sub_pos.mpr hβ1)).comp Real.tendsto_log_atTop
  have h₂ := tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have H := (((h₁.const_mul (a*β)).const_sub 1).add (h₂.const_mul (1-β)))
  simp only [mul_zero, sub_zero, add_zero] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop start] with t ht
  rw [curvature_arithmeticPower ha hβ ht]
  simp only [Function.comp_apply, neg_sub, div_eq_mul_inv]

theorem tendsto_curvature_arithmeticLogPower {a η : ℝ} (ha : 0 < a) (hη : 1 < η) :
    Tendsto (curvature (arithmeticLogPower a η)) atTop (𝓝 1) := by
  have h₁ := (log_rpow_div_atTop (η-1)).comp Real.tendsto_log_atTop
  have h₂ := tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop
  have h₃ := tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  have H := (((h₂.sub (h₁.const_mul (a*η))).sub ((h₃.mul h₂).const_mul (η-1))).const_add 1)
  simp only [mul_zero, sub_zero, add_zero] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop start] with t ht
  rw [curvature_arithmeticLogPower ha (zero_lt_one.trans hη) ht]
  simp only [Function.comp_apply, div_eq_mul_inv, sub_mul, one_mul]
  ring

theorem tendsto_curvature_robinPower {k : ℕ} (hk : 0 < k) :
    Tendsto (curvature (robinPower k)) atTop (𝓝 1) := by
  have H := ((tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul ((k : ℝ)-1)).const_sub 1
  simp only [mul_zero, sub_zero] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop start] with t ht
  rw [curvature_robinPower hk ht]
  rfl

end
end PaperIII
