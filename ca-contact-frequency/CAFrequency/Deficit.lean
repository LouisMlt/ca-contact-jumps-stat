module

public import CAFrequency.Geometry
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp

@[expose] public section

open scoped BigOperators

namespace CAFrequency

noncomputable section

def intervalMass (g : ℕ → ℝ) (u v : ℕ) : ℝ := ∑ i ∈ Finset.Ico u v, g i

def deficit (g : ℕ → ℝ) (η : ℝ) (ell h : ℕ) : ℝ :=
  max 0 (η - intervalMass g h (h + ell) / (ell : ℝ))

theorem deficit_nonneg (g : ℕ → ℝ) (η : ℝ) (ell h : ℕ) :
    0 ≤ deficit g η ell h := le_max_left _ _

theorem intervalMass_nonneg {g : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i) (u v : ℕ) :
    0 ≤ intervalMass g u v := Finset.sum_nonneg (fun i _ => hg i)

theorem intervalMass_mono_interval {g : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i)
    {u v a b : ℕ} (ha : a ≤ u) (hb : v ≤ b) :
    intervalMass g u v ≤ intervalMass g a b :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico ha hb) (fun i _ _ => hg i)

theorem intervalMass_split (g : ℕ → ℝ) {u v w : ℕ} (hu : u ≤ v) (hv : v ≤ w) :
    intervalMass g u v + intervalMass g v w = intervalMass g u w :=
  Finset.sum_Ico_consecutive g hu hv

theorem intervalMass_eq_sum_range (g : ℕ → ℝ) (u m : ℕ) :
    intervalMass g u (u + m) = ∑ i ∈ Finset.range m, g (u + i) := by
  unfold intervalMass
  rw [Finset.sum_Ico_eq_sum_range]
  simp

private theorem sum_shifted_interval_le {g : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i)
    {u v ell t : ℕ} (ht : t < ell) (hlen : ell ≤ v - u) :
    (∑ h ∈ Finset.Ico u (v - ell + 1), g (h + t)) ≤ intervalMass g u v := by
  classical
  have hmap : (Finset.Ico u (v - ell + 1)).image (fun h => h + t) ⊆ Finset.Ico u v := by
    intro i hi
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨_, _⟩ := Finset.mem_Ico.mp hh
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  calc
    _ = ∑ i ∈ (Finset.Ico u (v - ell + 1)).image (fun h => h + t), g i :=
      (Finset.sum_image (fun _ _ _ _ heq => Nat.add_right_cancel heq)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hmap (fun i _ _ => hg i)

/-- The sliding deficits pay for an interval with below-threshold gap mass.
The proof counts each gap at most ell times and uses only its nonnegativity. -/
theorem interval_deficit_lower {g : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i) {η : ℝ}
    {u v ell : ℕ} (he : 0 < ell) (hlen : ell ≤ v - u) :
    η * ((v - u : ℕ) + 1 - (ell : ℝ)) - intervalMass g u v ≤
      intervalMass (deficit g η ell) u v := by
  classical
  have hsum :
      (∑ h ∈ Finset.Ico u (v - ell + 1), intervalMass g h (h + ell)) ≤
        (ell : ℝ) * intervalMass g u v := by
    simp_rw [intervalMass_eq_sum_range]
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ _ ∈ Finset.range ell, intervalMass g u v :=
        Finset.sum_le_sum (fun t ht => sum_shifted_interval_le hg (Finset.mem_range.mp ht) hlen)
      _ = _ := by simp [nsmul_eq_mul]
  have hsum' : (∑ h ∈ Finset.Ico u (v - ell + 1), intervalMass g h (h + ell) / (ell : ℝ))
        ≤ intervalMass g u v := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, ← div_eq_mul_inv, div_le_iff₀ (by exact_mod_cast he)]
    simpa [mul_comm] using hsum
  have hlow :
      (∑ h ∈ Finset.Ico u (v - ell + 1), (η - intervalMass g h (h + ell) / (ell : ℝ))) ≤
        intervalMass (deficit g η ell) u (v - ell + 1) :=
    Finset.sum_le_sum (fun h _ => le_max_right _ _)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hlow
  have hc : ((v - ell + 1 - u : ℕ) : ℝ) = ((v - u : ℕ) : ℝ) + 1 - (ell : ℝ) := by
    have hh : (v - ell + 1 - u) + ell = (v - u) + 1 := by omega
    have h' : ((v - ell + 1 - u : ℕ) : ℝ) + (ell : ℝ) = ((v - u : ℕ) : ℝ) + 1 := by exact_mod_cast hh
    linarith
  have hd : intervalMass (deficit g η ell) u (v - ell + 1) ≤
      intervalMass (deficit g η ell) u v :=
    intervalMass_mono_interval (fun _ => deficit_nonneg _ _ _ _) le_rfl (by omega)
  rw [hc, mul_comm _ η] at hlow
  linarith only [hlow, hd, hsum']

/-- If an interval is long compared with ell and has average gap at most β,
its deficit mass is at least (η-β)/2 times its length. -/
theorem crowded_interval_charge {g : ℕ → ℝ} (hg : ∀ i, 0 ≤ g i)
    {β η : ℝ} {u v ell : ℕ} (he : 0 < ell) (hlen : ell ≤ v - u)
    (hscale : 2 * η * ell ≤ (η - β) * (v - u : ℕ))
    (hsmall : intervalMass g u v ≤ β * (v - u : ℕ)) (hη : 0 ≤ η) :
    (η - β) / 2 * (v - u : ℕ) ≤ intervalMass (deficit g η ell) u v := by
  have h := interval_deficit_lower hg he hlen (η := η)
  linarith only [h, hsmall, hscale, hη,
    show η * (((v - u : ℕ) : ℝ) + 1 - ell) =
      η * (v - u : ℕ) + η - η * ell by ring,
    show (η - β) * ((v - u : ℕ) : ℝ) = η * (v - u : ℕ) - β * (v - u : ℕ) by ring,
    show (η - β) / 2 * ((v - u : ℕ) : ℝ) =
      (η * (v - u : ℕ) - β * (v - u : ℕ)) / 2 by ring]

end
end CAFrequency
