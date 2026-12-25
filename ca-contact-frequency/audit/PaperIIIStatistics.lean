import audit.PaperIIIModel
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Normed.Group.Tannery

/-! Section 9 uses the same subcritical Borel masses as Paper II.
Index n counts internal vertices, so the positive face length is n+1. -/
open BorelRenewal CAFrequency Filter Set
open scoped Asymptotics BigOperators Topology
namespace PaperIII
noncomputable section

def borelRate (δ : ℝ) : ℝ := δ-1-Real.log δ

theorem borelRate_nonneg {δ : ℝ} (hδ : 0 < δ) : 0 ≤ borelRate δ :=
  sub_nonneg.mpr (Real.log_le_sub_one_of_pos hδ)

theorem borelReal_eq_stirling {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    borelReal δ n = Real.exp (-((n+1 : ℕ) : ℝ)*borelRate δ) /
      (δ*((n+1 : ℕ) : ℝ)*Real.sqrt (2*((n+1 : ℕ) : ℝ))*Stirling.stirlingSeq (n+1)) := by
  let m := (n+1 : ℕ)
  let M := (m : ℝ)
  have hM : 0 < M := by positivity
  have he : Real.exp (-M*borelRate δ) =
      Real.exp (-δ*M)*Real.exp 1 ^ m*δ^m := by
    rw [← Real.exp_nat_mul, ← Real.exp_log hδ, ← Real.exp_nat_mul, Real.exp_log hδ]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    unfold borelRate
    ring
  unfold borelReal borelMass
  rw [ENNReal.toReal_ofReal (by positivity)]
  change _ = Real.exp (-M*borelRate δ)/_
  rw [he,Stirling.stirlingSeq,div_pow,mul_pow]
  have hpow : δ^m = δ^n*δ := pow_succ _ _
  have hMpow : M^m = M^n*M := pow_succ _ _
  rw [hpow,hMpow]
  field_simp [hδ.ne',hM.ne',(Real.exp_pos 1).ne',
    (Real.sqrt_pos.mpr (show 0 < 2*M by positivity)).ne', (Nat.cast_pos.mpr (Nat.factorial_pos m) : (0 : ℝ) < m.factorial).ne']
  ring

def borelStirlingProfile (δ : ℝ) (n : ℕ) : ℝ :=
  Real.exp (-((n+1 : ℕ) : ℝ)*borelRate δ) /
    (δ*((n+1 : ℕ) : ℝ)*Real.sqrt (2*((n+1 : ℕ) : ℝ))*Real.sqrt Real.pi)

theorem borel_stirling_equivalent {δ : ℝ} (hδ : 0 < δ) :
    borelReal δ ~[atTop] borelStirlingProfile δ := by
  have hp (n : ℕ) : 0 < borelStirlingProfile δ n := by
    unfold borelStirlingProfile
    positivity
  rw [Asymptotics.isEquivalent_iff_tendsto_one (Eventually.of_forall fun n => (hp n).ne')]
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have H := (tendsto_const_nhds (x := Real.sqrt Real.pi)).div
    (Stirling.tendsto_stirlingSeq_sqrt_pi.comp
      (tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id)) hpi.ne'
  rw [div_self hpi.ne'] at H
  refine H.congr fun n => ?_
  have hSt := Stirling.stirlingSeq'_pos n
  change Real.sqrt Real.pi/Stirling.stirlingSeq (n+1) = borelReal δ n/borelStirlingProfile δ n
  rw [borelReal_eq_stirling hδ,borelStirlingProfile]
  field_simp [(Real.exp_pos _).ne',hδ.ne',hpi.ne',hSt.ne',
    (show (0 : ℝ) < (↑(n+1 : ℕ) : ℝ) by positivity).ne',
    (Real.sqrt_pos.mpr (show 0 < 2*(↑(n+1 : ℕ) : ℝ) by positivity)).ne']

theorem borelReal_near_critical_bound {δ : ℝ} (hδ : (1/2 : ℝ) ≤ δ) (n : ℕ) :
    borelReal δ n ≤ (2/Real.sqrt (2*Real.pi))*((n+1 : ℕ) : ℝ)^(-(3/2) : ℝ) := by
  have hδ' : 0 < δ := (by norm_num : (0 : ℝ) < 1/2).trans_le hδ
  let M := ((n+1 : ℕ) : ℝ)
  have hM : 0 < M := by positivity
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hst := Stirling.sqrt_pi_le_stirlingSeq (Nat.succ_ne_zero n)
  have hs : Real.sqrt (2*M) = Real.sqrt 2 * Real.sqrt M := Real.sqrt_mul (by norm_num) _
  have hm : M*Real.sqrt M = M^(3/2 : ℝ) := by
    rw [Real.sqrt_eq_rpow,mul_comm,← Real.rpow_add_one hM.ne']
    rw [show (1/2 : ℝ)+1=3/2 by norm_num]
  rw [borelReal_eq_stirling hδ']
  change _ ≤ (2/Real.sqrt (2*Real.pi))*M^(-(3/2) : ℝ)
  have he : Real.exp (-M*borelRate δ) ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hM.le) (borelRate_nonneg hδ'))
  have hden : 0 < (1/2 : ℝ)*M*Real.sqrt (2*M)*Real.sqrt Real.pi := by positivity
  have hden' : 0 < δ*M*Real.sqrt (2*M)*Stirling.stirlingSeq (n+1) :=
    mul_pos (by positivity) (Stirling.stirlingSeq'_pos n)
  calc
    _ ≤ 1/((1/2 : ℝ)*M*Real.sqrt (2*M)*Real.sqrt Real.pi) := by
      exact (div_le_div_of_nonneg_right he hden'.le).trans (div_le_div_of_nonneg_left (by norm_num) hden
        (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hδ hM.le)
          (Real.sqrt_nonneg _)) hst hpi.le (by positivity)))
    _ = _ := by
      rw [hs, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg hM.le, ← hm]
      ring

/-- The subcritical contact-rooted masses converge against every bounded
test on the positive integers. -/
theorem borel_contact_rooted_converges {g : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hg : ∀ n, |g n| ≤ M) :
    Tendsto (fun δ => ∑' n, g (n+1)*borelReal δ n) (𝓝[<] (1 : ℝ))
      (𝓝 (∑' n, g (n+1)*borelReal 1 n)) := by
  let s (n : ℕ) := M*((2/Real.sqrt (2*Real.pi))*((n+1 : ℕ) : ℝ)^(-(3/2) : ℝ))
  have hs : Summable s := by
    apply Summable.mul_left
    apply Summable.mul_left
    exact (summable_nat_add_iff 1).2 ((Real.summable_nat_rpow).2 (by norm_num))
  have hc (n : ℕ) : Tendsto (fun δ => borelReal δ n) (𝓝[<] (1 : ℝ)) (𝓝 (borelReal 1 n)) := by
    have H : ContinuousAt (fun δ => borelReal δ n) 1 := by
      apply ContinuousAt.congr (f := fun δ : ℝ => Real.exp (-δ*((n+1 : ℕ) : ℝ)) *
        (δ*((n+1 : ℕ) : ℝ))^n / (n+1).factorial) (by fun_prop)
      filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with δ hδ
      change 0 < δ at hδ
      unfold borelReal borelMass
      rw [ENNReal.toReal_ofReal (by positivity)]
    exact H.continuousWithinAt
  have hb : ∀ᶠ δ : ℝ in 𝓝[<] 1, ∀ n, ‖g (n+1)*borelReal δ n‖ ≤ s n := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (1/2 : ℝ) < 1 by norm_num))]
      with δ hδ n
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (borelReal_nonneg δ n)]
    exact mul_le_mul (hg _) (borelReal_near_critical_bound (show (1/2 : ℝ) ≤ δ from hδ.le) n)
      (borelReal_nonneg _ _) hM
  exact tendsto_tsum_of_dominated_convergence hs (fun n => (hc n).const_mul _) hb

theorem critical_borel_normalized : ∑' n, borelReal 1 n = 1 := by
  have H := borel_contact_rooted_converges (g := fun _ => 1) zero_le_one
    (by simp : ∀ _ : ℕ, |(1 : ℝ)| ≤ 1)
  simp only [one_mul] at H
  have H' : (fun δ => ∑' n, borelReal δ n) =ᶠ[𝓝[<] 1] fun _ => (1 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with δ h₁ h₀
    exact borelReal_normalized (show (0 : ℝ) ≤ δ from h₀.le) h₁
  exact tendsto_nhds_unique (H.congr' H') tendsto_const_nhds

theorem borelRate_near_critical {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    0 ≤ borelRate (1-ε)-ε^2/2 ∧ borelRate (1-ε)-ε^2/2 ≤ ε^3/(1-ε) := by
  let F (e : ℝ) := borelRate (1-e)-e^2/2
  have hd (e : ℝ) (he : e < 1) : HasDerivAt F (e^2/(1-e)) e := by
    have ha := (hasDerivAt_id e).const_sub (1 : ℝ)
    have h := ((ha.sub_const 1).sub (ha.log (sub_ne_zero.mpr he.ne'))).sub
      (((hasDerivAt_id e).pow 2).div_const 2)
    convert h using 1
    · rfl
    · simp only [id_eq, Nat.cast_ofNat, Nat.reduceSubDiff, pow_one, mul_one]
      field_simp [sub_ne_zero.mpr he.ne']
      ring
  obtain ⟨e,he,h⟩ := exists_deriv_eq_slope F hε
    (fun s hs => (hd s (hs.2.trans_lt hε')).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (hs.2.trans hε')).differentiableAt.differentiableWithinAt)
  have heq : F ε = (e^2/(1-e))*ε := by
    have hf : F 0 = 0 := by simp [F,borelRate]
    rwa [(hd e (he.2.trans hε')).deriv,hf,sub_zero,sub_zero,eq_div_iff hε.ne',eq_comm] at h
  change 0 ≤ F ε ∧ F ε ≤ _
  rw [heq]
  have hden := sub_pos.mpr hε'
  have he0 := sub_pos.mpr (he.2.trans hε')
  refine ⟨by positivity,?_⟩
  calc
    _ ≤ (ε^2/(1-ε))*ε := mul_le_mul_of_nonneg_right
      (div_le_div₀ (by positivity) (pow_le_pow_left₀ he.1.le he.2.le 2) hden
        (sub_le_sub_left he.2.le 1)) hε.le
    _ = _ := by ring

/-- Under transition-rooted sampling the size-biased mass is ε m p_m.
The verified Paper II Borel mean gives its normalization. -/
def transitionBorelReal (ε : ℝ) (n : ℕ) : ℝ :=
  ε*(borelReal (1-ε) n*((n+1 : ℕ) : ℝ))

theorem transitionBorelReal_normalized {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∑' n, transitionBorelReal ε n = 1 := by
  unfold transitionBorelReal
  rw [tsum_mul_left, borelReal_mean (sub_pos.mpr hε') (by linarith : 1-ε < 1)]
  rw [show 1-(1-ε)=ε by ring]
  exact mul_one_div_cancel hε.ne'


theorem tendsto_borelRate_div_square :
    Tendsto (fun ε : ℝ => borelRate (1-ε)/ε^2) (𝓝[>] 0) (𝓝 (1/2)) := by
  have H : Tendsto (fun ε : ℝ => 1/2+ε/(1-ε)) (𝓝[>] 0) (𝓝 (1/2)) := by
    have H' : ContinuousAt (fun ε : ℝ => 1/2+ε/(1-ε)) 0 := by fun_prop (disch := norm_num)
    simpa using H'.continuousWithinAt.tendsto
  refine tendsto_const_nhds.squeeze' H ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with ε hε hε'
    have hε₀ : 0 < ε := hε
    apply (le_div_iff₀ (pow_pos hε₀ 2)).mpr
    linarith only [(borelRate_near_critical hε₀ hε').1]
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with ε hε hε'
    have hε₀ : 0 < ε := hε
    change ε < 1 at hε'
    apply (div_le_iff₀ (pow_pos hε₀ 2)).mpr
    have he : (1/2+ε/(1-ε))*ε^2 = ε^2/2+ε^3/(1-ε) := by
      field_simp [sub_ne_zero.mpr (ne_of_gt hε')]
    rw [he]
    linarith only [(borelRate_near_critical hε₀ hε').2]

/-- At scale ε², the contact-rooted length tends to zero in probability.
This estimate uses the exact subcritical mean before taking the limit. -/
theorem contact_rooted_scaled_tail {ε a : ℝ} (hε : 0 < ε) (hε' : ε < 1) (ha : 0 < a) :
    (∑' n : ℕ, if a ≤ ε^2*((n+1 : ℕ) : ℝ) then borelMass (1-ε) n else 0) ≤
      ENNReal.ofReal (ε/a) := by
  calc
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (ε^2/a) * ((n+1 : ℕ) * borelMass (1-ε) n) := by
      apply ENNReal.tsum_le_tsum
      intro n
      split
      next hn =>
        rw [← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        have h : (1 : ℝ) ≤ (ε^2/a)*((n+1 : ℕ) : ℝ) := by
          rw [div_mul_eq_mul_div,le_div_iff₀ ha,one_mul]
          exact hn
        have h' := ENNReal.ofReal_le_ofReal h
        rw [ENNReal.ofReal_one] at h'
        exact (one_mul _).symm.le.trans (mul_le_mul_of_nonneg_right h' (by positivity))
      next _ => exact zero_le
    _ = _ := by
      rw [ENNReal.tsum_mul_left, borelMass_mean (sub_pos.mpr hε') (by linarith : 1-ε < 1),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [show 1-(1-ε)=ε by ring]
      field_simp [hε.ne']

theorem transitionBorelReal_scaled_formula {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) (n : ℕ) :
    transitionBorelReal ε n/ε^2 =
      Real.exp (-((n+1 : ℕ) : ℝ)*borelRate (1-ε)) /
        ((1-ε)*Real.sqrt (2*(ε^2*((n+1 : ℕ) : ℝ)))*Stirling.stirlingSeq (n+1)) := by
  let M := ((n+1 : ℕ) : ℝ)
  have hM : 0 < M := by positivity
  have hSt := Stirling.stirlingSeq'_pos n
  have hs : Real.sqrt (2*(ε^2*M)) = ε*Real.sqrt (2*M) := by
    rw [show 2*(ε^2*M) = ε^2*(2*M) by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hε.le]
  rw [transitionBorelReal,borelReal_eq_stirling (sub_pos.mpr hε'),hs]
  field_simp [hε.ne',hM.ne',(sub_pos.mpr hε').ne',hSt.ne',
    (Real.sqrt_pos.mpr (show 0 < 2*M by positivity)).ne']
  exact congrArg Real.sqrt (mul_comm (2 : ℝ) M)

/-- The pointwise limit of the size-biased mass divided by the mesh ε². -/
theorem transition_borel_local_limit {ι : Type*} {l : Filter ι} {ε : ι → ℝ} {n : ι → ℕ}
    (hε : Tendsto ε l (𝓝[>] 0)) (hn : Tendsto n l atTop) {x : ℝ} (hx : 0 < x)
    (hxlim : Tendsto (fun j => (ε j)^2*((n j+1 : ℕ) : ℝ)) l (𝓝 x)) :
    Tendsto (fun j => transitionBorelReal (ε j) (n j)/(ε j)^2) l
      (𝓝 (Real.exp (-x/2)/Real.sqrt (2*Real.pi*x))) := by
  have h₀ := hε.mono_right nhdsWithin_le_nhds
  have hr := tendsto_borelRate_div_square.comp hε
  have hnum := Real.continuous_exp.continuousAt.tendsto.comp (hxlim.mul hr).neg
  have hN := Stirling.tendsto_stirlingSeq_sqrt_pi.comp
    (tendsto_atTop_mono (fun j => Nat.le_succ (n j)) hn)
  have hd := ((h₀.const_sub (1 : ℝ)).mul (hxlim.const_mul 2).sqrt).mul hN
  simp only [sub_zero,one_mul] at hd
  have hD : 0 < Real.sqrt (2*x)*Real.sqrt Real.pi := by positivity
  have H := hnum.div hd hD.ne'
  rw [← Real.sqrt_mul (by positivity),show 2*x*Real.pi = 2*Real.pi*x by ring,
    show -(x*(1/2)) = -x/2 by ring] at H
  refine H.congr' ?_
  filter_upwards [hε.eventually self_mem_nhdsWithin,
    h₀.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with j hj hj'
  have hp : 0 < ε j := hj
  rw [transitionBorelReal_scaled_formula hp hj']
  change Real.exp (-((ε j)^2*((n j+1 : ℕ) : ℝ)*(borelRate (1-ε j)/(ε j)^2))) / _ = _
  congr 2
  field_simp [hp.ne']

/-- The §9 bridge for the available-left-window convention. The error
bound is an input for this pair of prefix and radius. -/
theorem critical_density_window_bound {x y : ℕ → ℝ} (hx : StrictMono x) (hy : StrictMono y)
    (Q N : ℕ) {Δ : ℝ}
    (hΔ : |prefixMean (CAFrequency.indicator (fun i => 0 ≤ windowSignedMargin x y Q i)) N -
      windowModelContactFrequency 1 Q| ≤ Δ) :
    density x y N ≤ windowModelContactFrequency 1 Q+Δ := by
  exact (density_le_window hx hy Q N (fun _ h => h)).trans (by linarith only [(abs_le.mp hΔ).2])

theorem critical_density_window_rate {x y : ℕ → ℝ} (hx : StrictMono x) (hy : StrictMono y)
    (h : VysotskyCriticalPersistence) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ Q in atTop, ∀ (N : ℕ) {Δ : ℝ},
      |prefixMean (CAFrequency.indicator (fun i => 0 ≤ windowSignedMargin x y Q i)) N -
        windowModelContactFrequency 1 Q| ≤ Δ →
      density x y N ≤ C*((Q+1 : ℕ) : ℝ)^(-(1/2) : ℝ)+Δ := by
  obtain ⟨B,hB,hB'⟩ := critical_window_contact_equivalent h
  obtain ⟨D,hD₀,hD⟩ := hB'.isBigO.exists_nonneg
  refine ⟨D*(Real.exp 1*B^2),by positivity,?_⟩
  filter_upwards [hD.bound] with Q hQ
  intro N Δ hΔ
  have hnonneg : 0 ≤ Real.exp 1*B^2*((Q+1 : ℕ) : ℝ)^(-(1/2) : ℝ) := by positivity
  have hQ' : windowModelContactFrequency 1 Q ≤
      D*(Real.exp 1*B^2*((Q+1 : ℕ) : ℝ)^(-(1/2) : ℝ)) := by
    change ‖windowModelContactFrequency 1 Q‖ ≤ D*‖Real.exp 1*B^2*((Q+1 : ℕ) : ℝ)^(-(1/2) : ℝ)‖ at hQ
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hnonneg] at hQ
    exact (le_abs_self _).trans hQ
  exact (critical_density_window_bound hx hy Q N hΔ).trans
    ((add_le_add hQ' (le_refl Δ)).trans_eq (by ring))

end
end PaperIII

#check PaperIII.borelReal_eq_stirling
#print axioms PaperIII.borelReal_eq_stirling
#check PaperIII.borel_stirling_equivalent
#print axioms PaperIII.borel_stirling_equivalent
#check PaperIII.borelReal_near_critical_bound
#print axioms PaperIII.borelReal_near_critical_bound
#check PaperIII.borel_contact_rooted_converges
#print axioms PaperIII.borel_contact_rooted_converges
#check PaperIII.borelRate_near_critical
#print axioms PaperIII.borelRate_near_critical
#check PaperIII.critical_borel_normalized
#print axioms PaperIII.critical_borel_normalized
#print PaperIII.transitionBorelReal
#print axioms PaperIII.transitionBorelReal
#check PaperIII.transitionBorelReal_normalized
#print axioms PaperIII.transitionBorelReal_normalized
#check PaperIII.contact_rooted_scaled_tail
#print axioms PaperIII.contact_rooted_scaled_tail
#check PaperIII.transition_borel_local_limit
#print axioms PaperIII.transition_borel_local_limit
#check PaperIII.critical_density_window_bound
#print axioms PaperIII.critical_density_window_bound
#check PaperIII.critical_density_window_rate
#print axioms PaperIII.critical_density_window_rate
