module

public import CAFrequency.Concentration
public import CAFrequency.Maximal
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter
open scoped BigOperators

namespace CAFrequency

noncomputable section

def thresholdGaps (z : ℕ → ℝ) (i : ℕ) : ℝ := (z (i + 1) - z i) / Real.log (z i)

theorem thresholdGaps_nonneg {z : ℕ → ℝ} (hm : Monotone z) (hz : ∀ i, 1 < z i) :
    ∀ i, 0 ≤ thresholdGaps z i :=
  fun i => div_nonneg (sub_nonneg.mpr (hm (Nat.le_succ i))) (Real.log_pos (hz i)).le

theorem thresholdGaps_mass_le {z : ℕ → ℝ} (hm : Monotone z) (hz : ∀ i, 1 < z i)
    {u v : ℕ} (huv : u ≤ v) :
    intervalMass (thresholdGaps z) u v ≤ (z v - z u) / Real.log (z u) := by
  have hpoint (i : ℕ) (hi : i ∈ Finset.Ico u v) :
      thresholdGaps z i ≤ (z (i + 1) - z i) / Real.log (z u) := by
    apply div_le_div_of_nonneg_left (sub_nonneg.mpr (hm (Nat.le_succ i))) (Real.log_pos (hz u))
    apply Real.log_le_log (by linarith only [hz u]) (hm (Finset.mem_Ico.mp hi).1)
  have hsum : (∑ i ∈ Finset.Ico u v, (z (i + 1) - z i)) = z v - z u := by
    clear hpoint
    induction v, huv using Nat.le_induction with
    | base => simp
    | succ v huv ih =>
      rw [Finset.sum_Ico_succ_top huv, ih]
      ring
  unfold intervalMass
  calc
    _ ≤ ∑ i ∈ Finset.Ico u v, (z (i + 1) - z i) / Real.log (z u) :=
      Finset.sum_le_sum hpoint
    _ = _ := by simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, hsum]

/-- Uniform coordinate estimate from the draft's sharp arithmetic reversal lemma.
The two-sided endpoint-location hypothesis is separate. -/
def ThresholdReversalBound (s z : ℕ → ℝ) (δ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ u : ℕ in atTop, ∀ v > u, s u ≤ s v →
    (z v - z u) / Real.log (z u) ≤ (δ + ε) * ((v - u : ℕ) + 1)

theorem longReversalsCrowded_of_threshold_bound {s z : ℕ → ℝ} {δ β : ℝ}
    (hm : Monotone z) (hz : ∀ i, 1 < z i) (hβ : δ < β)
    (hrev : ThresholdReversalBound s z δ) : LongReversalsCrowded s (thresholdGaps z) β := by
  let b := (δ + β) / 2
  have hdb : δ < b := by dsimp [b]; linarith
  have hb : b < β := by dsimp [b]; linarith
  obtain ⟨R, hR⟩ := exists_nat_gt (b / (β - b))
  refine ⟨R, ?_⟩
  filter_upwards [hrev (b - δ) (sub_pos.mpr hdb)] with u hu v hlen huv hs
  have hcast : (R : ℝ) ≤ (v - u : ℕ) := by exact_mod_cast (show R ≤ v - u by omega)
  have hle : b ≤ (β - b) * (v - u : ℕ) := by
    simpa only [mul_comm] using (div_le_iff₀ (sub_pos.mpr hb)).mp (hR.le.trans hcast)
  have hcoord := hu v huv hs
  rw [show δ + (b - δ) = b by ring] at hcoord
  apply (thresholdGaps_mass_le hm hz huv.le).trans (hcoord.trans ?_)
  nlinarith only [hle]

end
end CAFrequency
