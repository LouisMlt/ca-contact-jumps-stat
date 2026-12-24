import PaperIII.Curvature
import CAFrequency.CleanWindowLimit

open Filter Set CAFrequency
open scoped Topology
namespace PaperIII
noncomputable section

/-- Average derivative along a horizontal increment in the log coordinate. -/
def meanDerivative (f : ℝ → ℝ) (t d : ℝ) : ℝ := (f (t+d) - f t) / d

theorem meanDerivative_pos {f : ℝ → ℝ} (hf : Regular f) {t d : ℝ} (ht : start ≤ t)
    (hd : 0 < d) : 0 < meanDerivative f t d := by
  apply div_pos _ hd
  refine sub_pos.mpr (hf.mono ht (ht.trans ?_) (lt_add_of_pos_right _ hd))
  exact le_add_of_nonneg_right hd.le

private theorem Regular.D2 {f : ℝ → ℝ} (hf : Regular f) {x : ℝ} (hx : start < x) :
    HasDerivAt (deriv f) (deriv (deriv f) x) x := by
  have hc : ContDiffOn ℝ 1 (deriv f) (Ioi start) :=
    (hf.smooth.mono Ioi_subset_Ici_self).deriv_of_isOpen isOpen_Ioi (by norm_num)
  exact (hc.contDiffAt (Ioi_mem_nhds hx)).differentiableAt_one.hasDerivAt

/-- The order-two remainder with an intermediate point on the comparison ray. -/
theorem second_order_remainder {f : ℝ → ℝ} (hf : Regular f) {u v : ℝ} (hu : start < u)
    (huv : u < v) : ∃ ξ ∈ Ioo u v,
    f v - f u - deriv f u * (v-u) = deriv (deriv f) ξ * (v-u)^2 / 2 := by
  let F (x : ℝ) := f x - f u - deriv f u * (x-u)
  let G (x : ℝ) := (x-u)^2
  have hF (x : ℝ) (hx : start < x) : HasDerivAt F (deriv f x - deriv f u) x := by
    convert ((hf.D hx).sub_const (f u)).sub (((hasDerivAt_id x).sub_const u).const_mul (deriv f u)) using 1
    · funext y
      rfl
    · simp
  have hG (x : ℝ) : HasDerivAt G (2 * (x-u)) x := by
    convert (((hasDerivAt_id x).sub_const u).pow 2) using 1
    · funext y
      rfl
    · simp
  obtain ⟨c,hc,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F
    (fun x => deriv f x - deriv f u) huv
    (fun x hx => (hF x (hu.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => hF x (hu.trans hx.1)) G (fun x => 2 * (x-u))
    (fun x _ => (hG x).continuousAt.continuousWithinAt) (fun x _ => hG x)
  obtain ⟨ξ,hξ,hd⟩ := exists_hasDerivAt_eq_slope (deriv f) (deriv (deriv f)) hc.1
    (fun x hx => (hf.D2 (hu.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => hf.D2 (hu.trans hx.1))
  refine ⟨ξ, ⟨hξ.1, hξ.2.trans hc.2⟩, ?_⟩
  have hcn := (sub_pos.mpr hc.1).ne'
  have he' : (v-u)^2 * (deriv f c - deriv f u) =
      (f v - f u - deriv f u * (v-u)) * (2*(c-u)) := by
    simpa [F, G] using he
  rw [eq_div_iff hcn] at hd
  rw [← hd] at he'
  have hcancel := mul_right_cancel₀ hcn (show
      ((v-u)^2 * deriv (deriv f) ξ) * (c-u) =
        (2*(f v - f u - deriv f u * (v-u))) * (c-u) by
        linear_combination he')
  linarith

/-- For bounded relative changes tending to zero, positive derivatives have
asymptotically equal values. This uses curvature convergence on the entire tail. -/
theorem tendsto_deriv_ratio {ι : Type*} {l : Filter ι} {f : ℝ → ℝ} {κ : ℝ}
    (hf : Regular f) (hc : Tendsto (curvature f) atTop (𝓝 κ)) {t v : ι → ℝ}
    (ht : Tendsto t l atTop) (hv : ∀ᶠ i in l, t i < v i)
    (hr : Tendsto (fun i => v i / t i) l (𝓝 1)) :
    Tendsto (fun i => deriv f (v i) / deriv f (t i)) l (𝓝 1) := by
  classical
  have he : ∀ᶠ i in l, ∃ c ∈ Ioo (t i) (v i),
      Real.log (deriv f (v i)) - Real.log (deriv f (t i)) =
        -curvature f c * (Real.log (v i) - Real.log (t i)) := by
    filter_upwards [ht.eventually_gt_atTop start, hv] with i hi hj
    exact logD_change hf hi hj
  let c (i : ι) := if h : ∃ x ∈ Ioo (t i) (v i),
      Real.log (deriv f (v i)) - Real.log (deriv f (t i)) =
        -curvature f x * (Real.log (v i) - Real.log (t i))
    then Classical.choose h else t i
  have hce : ∀ᶠ i in l, c i ∈ Ioo (t i) (v i) ∧
      Real.log (deriv f (v i)) - Real.log (deriv f (t i)) =
        -curvature f (c i) * (Real.log (v i) - Real.log (t i)) :=
    he.mono (fun i hi => by simpa only [c, dite_eq_left hi] using Classical.choose_spec hi)
  have hct := tendsto_atTop_mono' l (hce.mono fun _ hi => hi.1.1.le) ht
  have hlog : Tendsto (fun i => Real.log (v i) - Real.log (t i)) l (𝓝 0) := by
    have H := (Real.continuousAt_log one_ne_zero).tendsto.comp hr
    rw [Real.log_one] at H
    refine H.congr' ?_
    filter_upwards [ht.eventually_gt_atTop (0 : ℝ), hv] with i hi hj
    exact Real.log_div (hi.trans hj).ne' hi.ne'
  have hprod := (hc.comp hct).neg.mul hlog
  rw [mul_zero] at hprod
  have hdiff := hprod.congr' (hce.mono fun _ hi => hi.2.symm)
  have h := Real.continuous_exp.continuousAt.tendsto.comp hdiff
  rw [Real.exp_zero] at h
  refine h.congr' ?_
  filter_upwards [ht.eventually_gt_atTop start, hv] with i hi hj
  change Real.exp (Real.log (deriv f (v i)) - Real.log (deriv f (t i))) = _
  rw [← Real.log_div (hf.pos _ (hi.trans hj)).ne' (hf.pos _ hi).ne',
    Real.exp_log (div_pos (hf.pos _ (hi.trans hj)) (hf.pos _ hi))]

private theorem tendsto_second_order_remainder {ι : Type*} {l : Filter ι} {f : ℝ → ℝ} {κ : ℝ}
    (hf : Regular f) (hc : Tendsto (curvature f) atTop (𝓝 κ)) {t d : ι → ℝ}
    (ht : Tendsto t l atTop) (hd : ∀ᶠ i in l, 0 < d i)
    (hdt : Tendsto (fun i => d i / t i) l (𝓝 0)) :
    Tendsto (fun i => (f (t i+d i) - f (t i) - deriv f (t i) * d i) /
      (deriv f (t i) * ((d i)^2 / t i))) l (𝓝 (-κ/2)) := by
  classical
  let P (i : ι) (c : ℝ) := c ∈ Ioo (t i) (t i+d i) ∧
    f (t i+d i) - f (t i) - deriv f (t i) * d i = deriv (deriv f) c * (d i)^2 / 2
  have hP : ∀ᶠ i in l, ∃ c, P i c := by
    filter_upwards [ht.eventually_gt_atTop start, hd] with i hi hj
    simpa [P] using second_order_remainder hf hi (lt_add_of_pos_right (t i) hj)
  let c (i : ι) := if h : ∃ x, P i x then Classical.choose h else t i
  have he : ∀ᶠ i in l, P i (c i) :=
    hP.mono (fun i hi => by simpa only [c, dite_eq_left hi] using Classical.choose_spec hi)
  have hlt : ∀ᶠ i in l, t i < c i := he.mono fun _ hi => hi.1.1
  have hct := tendsto_atTop_mono' l (hlt.mono fun _ hi => hi.le) ht
  have hrat : Tendsto (fun i => c i / t i) l (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add hdt
    rw [add_zero] at h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    · filter_upwards [hlt, ht.eventually_gt_atTop (0 : ℝ)] with i hi hp
      exact (le_div_iff₀ hp).mpr (by simpa using hi.le)
    · filter_upwards [he, ht.eventually_gt_atTop (0 : ℝ)] with i hi hp
      rw [← div_self hp.ne', ← add_div]
      exact div_le_div_of_nonneg_right hi.1.2.le hp.le
  have hmain := (((hc.comp hct).neg.mul (tendsto_deriv_ratio hf hc ht hlt hrat)).div hrat one_ne_zero).div_const 2
  simp only [mul_one, div_one] at hmain
  refine hmain.congr' ?_
  filter_upwards [he, hd, ht.eventually_gt_atTop start] with i hi hj hk
  change (-curvature f (c i) * (deriv f (c i) / deriv f (t i))) / (c i / t i) / 2 =
    (f (t i + d i) - f (t i) - deriv f (t i) * d i) / (deriv f (t i) * ((d i)^2 / t i))
  rw [hi.2, curvature]
  have hct0 := (start_pos.trans (hk.trans hi.1.1)).ne'
  have hdt0 := (hf.pos _ (hk.trans hi.1.1)).ne'
  field_simp [hct0, hdt0, hj.ne', (hf.pos _ hk).ne', (start_pos.trans hk).ne']

/-- Limits for the adjacent means, in units of the derivative at the first
endpoint. In the last limit the logarithmic difference is normalized by d/t. -/
theorem tendsto_adjacent_mean_derivatives {ι : Type*} {l : Filter ι} {f : ℝ → ℝ} {κ : ℝ}
    (hf : Regular f) (hc : Tendsto (curvature f) atTop (𝓝 κ)) {t d e : ι → ℝ}
    (ht : Tendsto t l atTop) (hd : ∀ᶠ i in l, 0 < d i) (he : ∀ᶠ i in l, 0 < e i)
    (hdt : Tendsto (fun i => d i / t i) l (𝓝 0))
    (hed : Tendsto (fun i => e i / d i) l (𝓝 1)) :
    Tendsto (fun i => meanDerivative f (t i) (d i) / deriv f (t i)) l (𝓝 1) ∧
    Tendsto (fun i => meanDerivative f (t i+d i) (e i) / deriv f (t i)) l (𝓝 1) ∧
    Tendsto (fun i => (Real.log (meanDerivative f (t i) (d i)) -
      Real.log (meanDerivative f (t i+d i) (e i))) / (d i / t i)) l (𝓝 κ) := by
  let A (i : ι) := meanDerivative f (t i) (d i) / deriv f (t i)
  let B (i : ι) := meanDerivative f (t i+d i) (e i) / deriv f (t i)
  let r (i : ι) := d i / t i
  let D (i : ι) := f (t i+d i) - f (t i) - deriv f (t i) * d i
  let E (i : ι) := f (t i+d i+e i) - f (t i) - deriv f (t i) * (d i+e i)
  let Q (i : ι) := deriv f (t i) * ((d i)^2 / t i)
  have hr : Tendsto r l (𝓝 0) := hdt
  have hD : Tendsto (fun i => D i / Q i) l (𝓝 (-κ/2)) :=
    tendsto_second_order_remainder hf hc ht hd hdt
  have hde : Tendsto (fun i => (d i+e i) / d i) l (𝓝 2) := by
    have H := hed.const_add 1
    norm_num at H
    refine H.congr' (hd.mono fun i hi => ?_)
    change 1 + e i / d i = (d i+e i)/d i
    rw [add_div, div_self hi.ne']
  have hdet : Tendsto (fun i => (d i+e i) / t i) l (𝓝 0) := by
    have H := hde.mul hdt
    rw [mul_zero] at H
    refine H.congr' (hd.mono fun i hi => ?_)
    change ((d i+e i) / d i) * (d i / t i) = (d i+e i) / t i
    field_simp [hi.ne']
  have hE0 := tendsto_second_order_remainder hf hc ht
    (hd.and he |>.mono fun _ hi => add_pos hi.1 hi.2) hdet
  have hE : Tendsto (fun i => E i / Q i) l (𝓝 (-κ*2)) := by
    convert (hE0.mul (hde.pow 2)).congr' ?_ using 1
    · norm_num
      ring
    filter_upwards [hd, he, ht.eventually_gt_atTop start] with i hi hj hk
    dsimp [E, Q]
    rw [← add_assoc]
    field_simp [hi.ne', (add_pos hi hj).ne', (hf.pos _ hk).ne', (start_pos.trans hk).ne']
  have hA' : Tendsto (fun i => (A i - 1) / r i) l (𝓝 (-κ/2)) := by
    refine hD.congr' ?_
    filter_upwards [hd, ht.eventually_gt_atTop start] with i hi hk
    dsimp [A, D, Q, r, meanDerivative]
    field_simp [hi.ne', (hf.pos _ hk).ne', (start_pos.trans hk).ne']
  have hB' : Tendsto (fun i => (B i - 1) / r i) l (𝓝 (-κ*3/2)) := by
    have H := (hE.sub hD).div hed one_ne_zero
    convert H.congr' ?_ using 1
    · field_simp
      ring
    filter_upwards [hd, he, ht.eventually_gt_atTop start] with i hi hj hk
    dsimp [B, E, D, Q, r, meanDerivative]
    field_simp [hi.ne', hj.ne', (hf.pos _ hk).ne', (start_pos.trans hk).ne']
    ring
  have hsmall (F : ι → ℝ) {c : ℝ} (hF : Tendsto (fun i => (F i-1) / r i) l (𝓝 c)) :
      Tendsto F l (𝓝 1) := by
    have H := (hF.mul hr).const_add 1
    rw [mul_zero, add_zero] at H
    refine H.congr' ?_
    filter_upwards [hd, ht.eventually_gt_atTop (0 : ℝ)] with i hi hj
    rw [div_mul_cancel₀ _ (div_pos hi hj).ne']
    ring
  have hA := hsmall A hA'
  have hB := hsmall B hB'
  refine ⟨hA,hB,?_⟩
  have hdiff : Tendsto (fun i => (A i-B i) / r i) l (𝓝 κ) := by
    have H := hA'.sub hB'
    convert H.congr' ?_ using 1
    · congr 1
      ring
    exact Eventually.of_forall fun i => by
      change (A i - 1) / r i - (B i - 1) / r i = (A i - B i) / r i
      rw [← sub_div]
      ring_nf
  have hL := hdiff.div hA one_ne_zero
  have hR := hdiff.div hB one_ne_zero
  simp only [div_one] at hL hR
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hR
  · filter_upwards [hd, he, ht.eventually_gt_atTop start] with i hi hj hk
    have ht' : start < t i + d i := hk.trans (lt_add_of_pos_right _ hi)
    have h1 := meanDerivative_pos hf hk.le hi
    have h2 := meanDerivative_pos hf ht'.le hj
    have hp := hf.pos _ hk
    have hb := (log_ratio_gap_bounds (div_pos h2 hp) (div_pos h1 hp)).1
    have hr' : 0 < r i := div_pos hi (start_pos.trans hk)
    have h := div_le_div_of_nonneg_right hb hr'.le
    rw [Real.log_div h1.ne' hp.ne', Real.log_div h2.ne' hp.ne'] at h
    simpa only [Pi.div_apply, A, B, r, div_right_comm, sub_sub_sub_cancel_right] using h
  · filter_upwards [hd, he, ht.eventually_gt_atTop start] with i hi hj hk
    have ht' : start < t i + d i := hk.trans (lt_add_of_pos_right _ hi)
    have h1 := meanDerivative_pos hf hk.le hi
    have h2 := meanDerivative_pos hf ht'.le hj
    have hp := hf.pos _ hk
    have hb := (log_ratio_gap_bounds (div_pos h2 hp) (div_pos h1 hp)).2
    have hr' : 0 < r i := div_pos hi (start_pos.trans hk)
    have h := div_le_div_of_nonneg_right hb hr'.le
    rw [Real.log_div h1.ne' hp.ne', Real.log_div h2.ne' hp.ne'] at h
    simpa only [Pi.div_apply, A, B, r, div_right_comm, sub_sub_sub_cancel_right] using h

end
end PaperIII
