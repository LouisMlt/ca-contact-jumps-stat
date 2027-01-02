module

public import CAFrequency.CommonParameter
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

open FixedLevelFaithful

namespace CAFrequency

noncomputable section

/-- The Cauchy mean-value expression for an ordinate exponential in an affine
interpolant of the log abscissa. -/
theorem exp_affine_rpow_secant {u v α K R ε : ℝ}
    (hu : 0 < u) (huv : u < v) (hα : 0 < α) :
    ∃ x ∈ Set.Ioo u v,
      (Real.exp (K * (R + ε * (v - u))) - Real.exp (K * R)) / (v ^ α - u ^ α) =
        (K / α) * ε * Real.exp (K * (R + ε * (x - u))) * x ^ (1 - α) := by
  let f (x : ℝ) := Real.exp (K * (R + ε * (x - u)))
  let f' (x : ℝ) := f x * (K * ε)
  let g (x : ℝ) := x ^ α
  let g' (x : ℝ) := α * x ^ (α - 1)
  have hf (x : ℝ) : HasDerivAt f (f' x) x := by
    have h := ((((hasDerivAt_id x).sub_const u).const_mul ε).const_add R).const_mul K
    simpa [f, f'] using h.exp
  have hg (x : ℝ) (hx : 0 < x) : HasDerivAt g (g' x) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hfc : ContinuousOn f (Set.Icc u v) :=
    fun x _ => (hf x).continuousAt.continuousWithinAt
  have hgc : ContinuousOn g (Set.Icc u v) :=
    fun x hx => (hg x (hu.trans_le hx.1)).continuousAt.continuousWithinAt
  obtain ⟨x, hx, h⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f f' huv hfc
    (fun x _ => hf x) g g' hgc (fun x hx => hg x (hu.trans hx.1))
  have hx0 := hu.trans hx.1
  have hwidth : 0 < g v - g u := sub_pos.mpr (Real.rpow_lt_rpow hu.le huv hα)
  have hgd : 0 < g' x := mul_pos hα (Real.rpow_pos_of_pos hx0 _)
  have hmain : (f v - f u) / (g v - g u) = f' x / g' x := by
    apply (div_eq_div_iff hwidth.ne' hgd.ne').mpr
    simpa only [mul_comm] using h.symm
  have hpow : x ^ (α - 1) * x ^ (1 - α) = 1 := by
    rw [← Real.rpow_add hx0, show α - 1 + (1 - α) = 0 by ring, Real.rpow_zero]
  have hpowinv : (x ^ (α - 1))⁻¹ = x ^ (1 - α) := by
    apply inv_eq_of_mul_eq_one_right
    exact hpow
  refine ⟨x, hx, ?_⟩
  have hfu : f u = Real.exp (K * R) := by simp [f]
  rw [← hfu]
  change (f v - f u) / (g v - g u) = _
  refine hmain.trans ?_
  dsimp [f', g', f]
  rw [div_eq_mul_inv (Real.exp _ * (K * ε)), mul_inv, hpowinv]
  rw [div_eq_mul_inv]
  ring

/-- The exact identity is valid on all classical CA edges, including tie
edges, because the two states share a maximizing parameter. -/
theorem ca_slope_mean_value {a : ℕ → ℕ} {z : ℕ → ℝ} {k : ℕ} {α : ℝ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z) (hα : 0 < α) (i : ℕ) :
    ∃ v ∈ Set.Ioo (Real.log (a i : ℝ)) (Real.log (a (i+1) : ℝ)),
      caSlope k α a i = ((k : ℝ) / α) * firstCritical (z i) *
        Real.exp ((k : ℝ) * (Real.log (rho (a i)) +
          firstCritical (z i) * (v - Real.log (a i : ℝ)))) * v ^ (1 - α) := by
  have hi : 1 < a i := by have := (tail_state_allowed ha i).2; omega
  have ht : 0 < Real.log (a i : ℝ) := Real.log_pos (by exact_mod_cast hi)
  have hab := ha.strictMono (Nat.lt_succ_self i)
  have htv : Real.log (a i : ℝ) < Real.log (a (i + 1) : ℝ) :=
    Real.log_lt_log (by exact_mod_cast (show 0 < a i by omega)) (by exact_mod_cast hab)
  obtain ⟨v, hv, h⟩ :=
    exp_affine_rpow_secant (K := (k : ℝ)) (R := Real.log (rho (a i)))
      (ε := firstCritical (z i)) ht htv hα
  refine ⟨v, hv, ?_⟩
  rw [← h]
  have hR := ca_threshold_log_increment hz i
  rw [← hR]
  have hr₁ := rho_pos (show 0 < a i by omega)
  have hr₂ := rho_pos (show 0 < a (i + 1) by have := (tail_state_allowed ha (i + 1)).2; omega)
  have yeq {r : ℝ} (hr : 0 < r) : Real.exp ((k : ℝ) * Real.log r) = r ^ k := by
    rw [mul_comm, ← Real.rpow_def_of_pos hr, Real.rpow_natCast]
  simp only [add_sub_cancel, yeq hr₁, yeq hr₂]
  rfl

end
end CAFrequency
