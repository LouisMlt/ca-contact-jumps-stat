module

public import CAFrequency.Counting
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter
open scoped BigOperators

namespace CAFrequency

noncomputable section

/-- Only the density of fixed-length windows below the gap threshold is used. -/
def CrowdedWindowsRare (g : ℕ → ℝ) (η : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ ell : ℕ, 0 < ell ∧ ∀ᶠ N : ℕ in atTop,
    (prefixCount (fun i => intervalMass g i (i + ell) < η * ell) N : ℝ) ≤ ε * N

theorem windowDeficitsSmall_of_crowdedWindowsRare {g : ℕ → ℝ} {η : ℝ}
    (hg : ∀ i, 0 ≤ g i) (hη : 0 ≤ η) (hw : CrowdedWindowsRare g η) :
    WindowDeficitsSmall g η := by
  intro ε hε
  let C := η + 1
  have hC : 0 < C := by dsimp [C]; linarith
  obtain ⟨ell, he, hw⟩ := hw (ε / C) (div_pos hε hC)
  have hE : 0 < (ell : ℝ) := by exact_mod_cast he
  refine ⟨ell, he, ?_⟩
  filter_upwards [hw] with N hN
  rw [prefixCount_eq_mass] at hN
  let p (i : ℕ) := intervalMass g i (i + ell) < η * ell
  have hb (i : ℕ) : deficit g η ell i ≤ C * indicator p i := by
    classical
    by_cases hi : p i
    · rw [indicator, ite_eq_left hi, mul_one, deficit]
      exact max_le hC.le (by
        have h := div_nonneg (intervalMass_nonneg hg i (i + ell)) hE.le
        dsimp [C]
        linarith)
    · have h := (le_div_iff₀ hE).mpr (le_of_not_gt hi)
      rw [indicator, ite_eq_right hi, mul_zero, deficit]
      exact max_le le_rfl (sub_nonpos.mpr h)
  change intervalMass (indicator p) 0 N ≤ ε / C * N at hN
  calc
    _ ≤ ∑ i ∈ Finset.Ico 0 N, C * indicator p i :=
      Finset.sum_le_sum (fun i _ => hb i)
    _ = C * intervalMass (indicator p) 0 N := by rw [intervalMass, Finset.mul_sum]
    _ ≤ C * (ε / C * N) := mul_le_mul_of_nonneg_left hN hC.le
    _ = _ := by rw [← mul_assoc, mul_div_cancel₀ _ hC.ne']

/-- A pointwise upper-tail first-moment estimate from a second moment.
In a window with mass x ≥ h and sub-threshold mean μ, the tail can be
size-biased by x directly. -/
theorem crowded_mass_le_square {x h μ a : ℝ} (hh : 0 ≤ h) (hx : h ≤ x)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hμ : μ ≤ (1 - a) * h) :
    a ^ 2 * h * x ≤ (x - μ) ^ 2 := by
  have hx0 := hh.trans hx
  have hb := hμ.trans (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ha'))
  have hax : a * x ≤ x - μ := by linarith
  have hsq := pow_le_pow_left₀ (mul_nonneg ha hx0) hax 2
  calc
    a ^ 2 * h * x ≤ a ^ 2 * x * x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx (sq_nonneg a)) hx0
    _ = (a * x) ^ 2 := by ring
    _ ≤ _ := hsq

/-- The fourth-order support budget forces α > 3/4 for this class of
majorants, even when there is no marked guard. -/
theorem support_budget_implies_alpha_bound {α c σ τ : ℝ}
    (hα : α < 1) (hσ : 0 < σ) (hτ : 0 ≤ τ) (hbudget : 2 * τ + 4 * σ < 1)
    (henergy : 1 ≤ c * σ) (hmean : c * (1 - α) < 1) : 3 / 4 < α := by
  have hpos : 0 < 1 - α := sub_pos.mpr hα
  have hc : 0 < c := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h hσ.le
    linarith
  have hcomp : 1 - α < σ := lt_of_mul_lt_mul_left (hmean.trans_le henergy) hc.le
  linarith

end
end CAFrequency
