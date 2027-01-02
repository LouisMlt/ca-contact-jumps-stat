module

public import CAFrequency.Arithmetic

@[expose] public section

namespace CAFrequency

/-- In a sorted tie block, deleting any one selected prime produces an
earlier state. The ratio bound is independent of the number of tied primes. -/
theorem tied_adjacent_log_width {allowed : ℕ → Prop} {a b p w : ℕ} {z : ℝ}
    (ha : 0 < a) (hw : 0 < w) (hp : 1 < p) (hpz : (p : ℝ) ≤ z)
    (hb : b = w * p) (hw' : allowed w)
    (hadj : ∀ u, allowed u → u < b → u ≤ a) :
    Real.log (b : ℝ) - Real.log (a : ℝ) ≤ Real.log z := by
  have hwb : w < b := by rw [hb]; nlinarith
  have hwa := hadj w hw' hwb
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hw0 : (0 : ℝ) < w := by exact_mod_cast hw
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have hlogs := Real.log_le_log hw0 (show (w : ℝ) ≤ a by exact_mod_cast hwa)
  have hz := Real.log_le_log hp0 hpz
  rw [hb, Nat.cast_mul, Real.log_mul hw0.ne' hp0.ne']
  linarith only [hlogs, hz]

/-- Strict individual slope ordering is stronger than global edge support. -/
theorem supporting_edge_can_fail_slope_order :
    ∃ x y : ℕ → ℝ, StrictMono x ∧ Supports x y 2 (edgeSlope x y 2) ∧
      edgeSlope x y 0 < edgeSlope x y 2 := by
  let x (i : ℕ) := (i : ℝ)
  let y (i : ℕ) := if i = 0 then (0 : ℝ) else if i = 1 then 2 else
    if i = 2 then 8 else 11 + ((i : ℝ) - 3)
  have hx : StrictMono x := fun i j hij => by dsimp [x]; exact_mod_cast hij
  have h2 : edgeSlope x y 2 = 3 := by norm_num [edgeSlope, secant, x, y]
  have h0 : edgeSlope x y 0 = 2 := by norm_num [edgeSlope, secant, x, y]
  refine ⟨x, y, hx, ?_, by rw [h0, h2]; norm_num⟩
  rw [h2]
  refine ⟨by norm_num, fun j => ?_⟩
  rcases eq_or_ne j 0 with rfl | h0
  · norm_num [x, y]
  rcases eq_or_ne j 1 with rfl | h1
  · norm_num [x, y]
  rcases eq_or_ne j 2 with rfl | h2'
  · norm_num [x, y]
  have h : (3 : ℝ) ≤ j := by exact_mod_cast (show 3 ≤ j by omega)
  simp [x, y, h0, h1, h2']
  linarith only [h]

end CAFrequency
