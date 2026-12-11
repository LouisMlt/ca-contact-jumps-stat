module

public import CAFrequency.Counting
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter

namespace CAFrequency

noncomputable section

/-- A distant slope out of the order required for an edge to support. -/
def RemoteObstruction (s : ℕ → ℝ) (Q i : ℕ) : Prop :=
  (∃ j < i, j + Q ≤ i ∧ s j < s i) ∨
  (∃ j > i, i + Q ≤ j ∧ s i < s j)

/-- Weak local inequalities suffice, including equal slopes. -/
def LocalSlopeOrder (s : ℕ → ℝ) (Q i : ℕ) : Prop :=
  (∀ j < i, i < j + Q → s i ≤ s j) ∧ (∀ j > i, j < i + Q → s j ≤ s i)

def RemoteObstructionsSmall (s : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ Q : ℕ, ∀ᶠ N : ℕ in atTop,
    (prefixCount (RemoteObstruction s Q) N : ℝ) ≤ ε * N

/-- One uniform lower bound, for all fixed guard radii. -/
def UniformlyLocallyOrdered (s : ℕ → ℝ) (p : ℕ → Prop) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ Q : ℕ, ∀ᶠ N : ℕ in atTop,
    d * N ≤ (prefixCount (fun i => p i ∧ LocalSlopeOrder s Q i) N : ℝ)

theorem prefixCount_remove_atMost (p q : ℕ → Prop) (N : ℕ) :
    (prefixCount p N : ℝ) ≤ (prefixCount (fun i => p i ∧ ¬ q i) N : ℝ) + prefixCount q N := by
  classical
  simp only [prefixCount_eq_mass, intervalMass, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases hp : p i <;> by_cases hq : q i <;> simp [indicator, hp, hq]

theorem slope_order_of_local_no_remote {s : ℕ → ℝ} {Q i : ℕ}
    (hl : LocalSlopeOrder s Q i) (hr : ¬ RemoteObstruction s Q i) :
    (∀ j < i, s i ≤ s j) ∧ (∀ j > i, s j ≤ s i) := by
  constructor
  · intro j hj
    by_cases hh : i < j + Q
    · exact hl.1 j hj hh
    exact le_of_not_gt (fun hb => hr (Or.inl ⟨j, hj, by omega, hb⟩))
  · intro j hj
    by_cases hh : j < i + Q
    · exact hl.2 j hj hh
    exact le_of_not_gt (fun hb => hr (Or.inr ⟨j, hj, by omega, hb⟩))

/-- A uniform supply of locally ordered candidates survives the removal of the
distant obstructions and gives genuinely globally supporting edges. -/
theorem positive_supporting_edges {x y : ℕ → ℝ} (hx : StrictMono x) {p : ℕ → Prop}
    (h0 : ∀ i, p i → 0 ≤ edgeSlope x y i)
    (hl : UniformlyLocallyOrdered (edgeSlope x y) p)
    (hr : RemoteObstructionsSmall (edgeSlope x y)) :
    PositiveLowerFrequency (fun i => p i ∧ Supports x y i (edgeSlope x y i)) := by
  obtain ⟨d, hd, hl⟩ := hl
  obtain ⟨Q, hr⟩ := hr (d / 2) (by positivity)
  apply positiveFrequency_mono (p := fun i => (p i ∧ LocalSlopeOrder (edgeSlope x y) Q i) ∧
    ¬ RemoteObstruction (edgeSlope x y) Q i)
  · intro i h
    obtain ⟨hleft, hright⟩ := slope_order_of_local_no_remote h.1.2 h.2
    exact ⟨h.1.1, support_of_slope_order hx (h0 i h.1.1) hleft hright⟩
  refine ⟨d / 2, by positivity, ?_⟩
  filter_upwards [hl Q, hr] with N hN hb
  have hh := prefixCount_remove_atMost (fun i => p i ∧ LocalSlopeOrder (edgeSlope x y) Q i)
    (RemoteObstruction (edgeSlope x y) Q) N
  linarith only [hN, hb, hh, show d * (N : ℝ) = 2 * (d / 2 * N) by ring]

end
end CAFrequency
