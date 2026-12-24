import PaperIII.Curvature
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The supercritical exclusion in Paper III Theorem 6. -/
open Filter Set CAFrequency FixedLevelFaithful
open scoped Topology
namespace PaperIII
noncomputable section

theorem bounded_of_supercritical {f : ℝ → ℝ} {κ : ℝ} (hf : Regular f)
    (hκ : 1 < κ) (hc : Tendsto (curvature f) atTop (𝓝 κ)) :
    BddAbove (f '' Ici start) := by
  let δ := (κ - 1) / 2
  have hd : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨A,hA⟩ := eventually_atTop.mp (hc.eventually
    (Ioi_mem_nhds (show 1+δ < κ by dsimp [δ]; linarith)))
  let u := max A (start + 1)
  have hu : start < u := (by linarith : start < start + 1).trans_le (le_max_right _ _)
  have hu0 := start_pos.trans hu
  let C := deriv f u * u ^ (1+δ)
  have hC : 0 < C := mul_pos (hf.pos u hu) (Real.rpow_pos_of_pos hu0 _)
  have hderiv (v : ℝ) (hv : u < v) : deriv f v ≤ C * v ^ (-δ - 1) := by
    obtain ⟨c,hc,hD⟩ := logD_change hf hu hv
    have hc' := hA c ((le_max_left A (start+1)).trans hc.1.le)
    have hlog := sub_nonneg.mpr (Real.log_le_log hu0 hv.le)
    have hcmp := mul_le_mul_of_nonneg_right hc'.le hlog
    have hv0 := hu0.trans hv
    have hpos := hf.pos v (hu.trans hv)
    apply (Real.log_le_log_iff hpos (mul_pos hC (Real.rpow_pos_of_pos hv0 _))).mp
    rw [Real.log_mul hC.ne' (Real.rpow_pos_of_pos hv0 _).ne', Real.log_rpow hv0]
    change Real.log (deriv f v) ≤ Real.log (deriv f u * u ^ (1 + δ)) + (-δ-1) * Real.log v
    rw [Real.log_mul (hf.pos u hu).ne' (Real.rpow_pos_of_pos hu0 _).ne', Real.log_rpow hu0]
    linarith only [hD, hcmp, show (1+δ)*(Real.log v-Real.log u) =
      (1+δ)*Real.log v - (1+δ)*Real.log u by ring,
      show (-δ-1)*Real.log v = -(1+δ)*Real.log v by ring]
  let g (v : ℝ) := -(C/δ) * v ^ (-δ) - f v
  have hcont : ContinuousOn g (Ici u) := by
    exact (continuousOn_const.mul (continuousOn_id.rpow_const (fun v hv =>
      Or.inl (hu0.trans_le hv).ne'))).sub (hf.smooth.continuousOn.mono
        (fun v hv => hu.le.trans hv))
  have hg' (v : ℝ) (hv : u < v) : HasDerivAt g (C * v ^ (-δ - 1) - deriv f v) v := by
    have h1 := (Real.hasDerivAt_rpow_const (p := -δ)
      (Or.inl (hu0.trans hv).ne')).const_mul (-(C/δ))
    have he : -(C/δ) * (-δ * v^(-δ-1)) = C*v^(-δ-1) := by
      field_simp [hd.ne']
    rw [← he]
    exact h1.sub (hf.D (hu.trans hv))
  have hg : MonotoneOn g (Ici u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) hcont
    · rw [interior_Ici]
      exact fun _ hv => (hg' _ hv).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro v hv
      rw [(hg' v hv).deriv]
      exact sub_nonneg.mpr (hderiv v hv)
  refine ⟨f u + (C/δ) * u^(-δ), ?_⟩
  rintro _ ⟨v,hv,rfl⟩
  rcases le_total v u with huv | huv
  · have h := hf.mono.monotoneOn hv hu.le huv
    exact h.trans (le_add_of_nonneg_right (by positivity))
  · have h := hg (show u ∈ Ici u from mem_Ici.mpr le_rfl) huv huv
    dsimp [g] at h
    linarith only [h, mul_nonneg (div_nonneg hC.le hd.le) (Real.rpow_nonneg (hu0.le.trans huv) (-δ))]

theorem no_supercritical_contacts {a : ℕ → ℕ} {z : ℕ → ℝ} {γ κ : ℝ} {k : ℕ}
    {f : ℝ → ℝ} (ha : CATailEnumeration a) (sc : CAThresholdScales a z γ)
    (hk : 0 < k) (hf : Regular f) (hκ : 1 < κ)
    (hc : Tendsto (curvature f) atTop (𝓝 κ)) :
    ∀ i, ¬ IsContact (abscissa f a) (caY k a) i := by
  obtain ⟨B,hB⟩ := bounded_of_supercritical hf hκ hc
  have hi : Tendsto caIndexLog atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_mono
      (fun n : ℕ => show (n : ℝ) ≤ (n : ℝ) + 2 by linarith) tendsto_natCast_atTop_atTop)
  have hlog := ((Real.tendsto_log_atTop.comp hi).atTop_add sc.ordinate)
  have ht : Tendsto (fun i => Real.log (rho (a i))) atTop atTop :=
    hlog.congr (by intro i; dsimp; ring)
  have hy : Tendsto (caY k a) atTop atTop := by
    refine (Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop (Nat.cast_pos.mpr hk) ht)).congr ?_
    intro i
    have hr := rho_pos (show 0 < a i by have := (tail_state_allowed ha i).2; omega)
    simp only [Function.comp_apply, caY, Y, mul_comm (k : ℝ), ← Real.rpow_def_of_pos hr,
      Real.rpow_natCast]
  rintro i ⟨s,hs⟩
  obtain ⟨j,hj⟩ := (hy.eventually_gt_atTop (caY k a i + (B - abscissa f a i) * s)).exists
  have hh := hB ⟨time a j,time_ge ha j,rfl⟩
  have hh' : abscissa f a j ≤ B := hh
  exact hj.not_ge ((hs.2 j).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (sub_le_sub_right hh' _) hs.1)))

end
end PaperIII
