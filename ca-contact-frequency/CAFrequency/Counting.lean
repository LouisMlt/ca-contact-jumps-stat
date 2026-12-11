module

public import CAFrequency.FaceMass
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter
open scoped BigOperators

namespace CAFrequency

noncomputable section

open Classical in
def indicator (p : ℕ → Prop) (i : ℕ) : ℝ := if p i then 1 else 0

theorem indicator_nonneg (p : ℕ → Prop) (i : ℕ) : 0 ≤ indicator p i := by
  classical
  unfold indicator
  split_ifs <;> norm_num

theorem indicator_le_one (p : ℕ → Prop) (i : ℕ) : indicator p i ≤ 1 := by
  classical
  unfold indicator
  split_ifs <;> norm_num

theorem intervalMass_indicator_le (p : ℕ → Prop) (u v : ℕ) :
    intervalMass (indicator p) u v ≤ (v - u : ℕ) := by
  unfold intervalMass
  calc
    _ ≤ ∑ _ ∈ Finset.Ico u v, (1 : ℝ) := Finset.sum_le_sum fun i _ => indicator_le_one _ _
    _ = _ := by simp [Nat.card_Ico]

theorem prefixCount_eq_mass (p : ℕ → Prop) (N : ℕ) :
    (prefixCount p N : ℝ) = intervalMass (indicator p) 0 N := by
  classical
  unfold prefixCount intervalMass indicator
  rw [Nat.Ico_zero_eq_range]
  exact Finset.natCast_card_filter _ _

theorem eventual_candidate_mass {p : ℕ → Prop} (hp : PositiveLowerFrequency p)
    {c : ℕ → ℕ} (hc : StrictMono c) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ J : ℕ in atTop, d * c J ≤ intervalMass (indicator p) (c 0) (c J) := by
  obtain ⟨d, hd, h⟩ := hp
  have hd' : 0 < d / 2 := by positivity
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 h
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((c 0 : ℝ) / (d / 2))
  refine ⟨d / 2, hd', eventually_atTop.2 ⟨max N₀ N₁, fun J hJ => ?_⟩⟩
  have hpc := hN₀ (c J) ((le_max_left _ _).trans (hJ.trans hc.le_apply))
  rw [prefixCount_eq_mass] at hpc
  have hinit := intervalMass_indicator_le p 0 (c 0)
  rw [Nat.sub_zero] at hinit
  have hsplit := intervalMass_split (indicator p) (Nat.zero_le (c 0)) (hc.monotone (Nat.zero_le J))
  have hh : (c 0 : ℝ) ≤ (d / 2) * c J := by
    have hcast : (N₁ : ℝ) ≤ c J := by
      exact_mod_cast (le_max_right N₀ N₁).trans (hJ.trans hc.le_apply)
    have hu := (div_le_iff₀ hd').mp (hN₁.le.trans hcast)
    simpa only [mul_comm] using hu
  linarith only [hpc, hinit, hsplit, hh, show d * (c J : ℝ) = 2 * (d / 2 * c J) by ring]

/-- The unique completed gap starting at or before an eligible edge index. -/
theorem index_in_contact_gap {c : ℕ → ℕ} (hc : StrictMono c) {i : ℕ} (hi : c 0 ≤ i) :
    ∃ j, c j ≤ i ∧ i < c (j + 1) := by
  let hex : ∃ l, i < c l := ⟨i + 1, (Nat.lt_succ_self i).trans_le hc.le_apply⟩
  let m := Nat.find hex
  have hm : i < c m := Nat.find_spec hex
  have hm0 : 0 < m := by
    by_contra h
    have he : m = 0 := by omega
    exact (not_lt_of_ge hi) (he ▸ hm)
  refine ⟨m - 1, ?_, ?_⟩
  · exact le_of_not_gt (Nat.find_min hex (show m - 1 < m by omega))
  · have he : m - 1 + 1 = m := by omega
    rwa [he]

/-- A strictly rising block excludes all its proper interior vertices. -/
theorem rising_block_excludes_contacts {x y : ℕ → ℝ} (hx : StrictMono x) {i m : ℕ}
    (hs : ∀ j, i ≤ j → j + 1 < i + m → edgeSlope x y j < edgeSlope x y (j + 1)) :
    ∀ j, i < j → j < i + m → ¬ IsContact x y j := by
  intro j hj hj'
  have he : j - 1 + 1 = j := by omega
  have h := not_contact_of_increasing_slopes hx (hs (j - 1) (by omega) (by omega))
  rwa [he] at h

theorem covers_rising_block {x y : ℕ → ℝ} (hx : StrictMono x) {c : ℕ → ℕ} (hc : StrictMono c)
    (hcontact : ∀ j, IsContact x y (c j)) {i m : ℕ} (hi : c 0 ≤ i)
    (hs : ∀ j, i ≤ j → j + 1 < i + m → edgeSlope x y j < edgeSlope x y (j + 1)) :
    ∃ j, c j ≤ i ∧ i < c (j + 1) ∧ i + m ≤ c (j + 1) := by
  obtain ⟨j, hl, hr⟩ := index_in_contact_gap hc hi
  refine ⟨j, hl, hr, ?_⟩
  by_contra hh
  exact rising_block_excludes_contacts hx hs _ hr (by omega) (hcontact (j + 1))

/-- Each candidate edge is charged to its containing contact gap. On a short gap
the number of candidates is bounded by its length, while long gaps cost edge mass. -/
theorem positive_jump_frequency_of_tight {c : ℕ → ℕ} (hc : StrictMono c)
    (ht : EdgeMassTight c) {p good : ℕ → Prop} (hp : PositiveLowerFrequency p)
    (htag : ∀ j i, c j ≤ i → i < c (j + 1) → p i → good j) :
    PositiveLowerFrequency good := by
  classical
  obtain ⟨d, hd, hmass⟩ := eventual_candidate_mass hp hc
  obtain ⟨K, hK⟩ := ht (d / 2) (by positivity)
  let A : ℝ := (K + 1 : ℕ)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨(d / 2) / A, by positivity, ?_⟩
  filter_upwards [hmass, hK] with J hJ hlong
  have hbound (j : ℕ) :
      intervalMass (indicator p) (c j) (c (j + 1)) ≤
        (if K < faceLength c j then (faceLength c j : ℝ) else 0) + A * indicator good j := by
    by_cases hl : K < faceLength c j
    · simp only [ite_eq_left hl]
      exact (intervalMass_indicator_le _ _ _).trans
        (le_add_of_nonneg_right (mul_nonneg hA.le (indicator_nonneg _ _)))
    · rw [ite_eq_right hl, zero_add]
      by_cases hg : good j
      · rw [indicator, ite_eq_left hg, mul_one]
        apply (intervalMass_indicator_le _ _ _).trans
        dsimp [A]
        have hh : c (j + 1) - c j ≤ K + 1 := by
          change faceLength c j ≤ K + 1
          omega
        exact_mod_cast hh
      · have hz : intervalMass (indicator p) (c j) (c (j + 1)) = 0 := by
          unfold intervalMass
          apply Finset.sum_eq_zero
          intro i hi
          obtain ⟨hi₁, hi₂⟩ := Finset.mem_Ico.mp hi
          simp [indicator, show ¬p i from fun h => hg (htag j i hi₁ hi₂ h)]
        rw [hz, indicator, ite_eq_right hg, mul_zero]
  have hsum := Finset.sum_le_sum (s := Finset.range J) (fun j _ => hbound j)
  rw [faceMass_sum hc, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hs : (∑ j ∈ Finset.range J, indicator good j) = (prefixCount good J : ℝ) := by
    rw [prefixCount_eq_mass, intervalMass, Nat.Ico_zero_eq_range]
  rw [hs] at hsum
  have hcast : (J : ℝ) ≤ c J := by exact_mod_cast hc.le_apply
  have hn : d / 2 * (J : ℝ) ≤ A * (prefixCount good J : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hcast (show 0 ≤ d / 2 by positivity)
    change intervalMass (indicator p) (c 0) (c J) ≤
      longFaceMass c K J + A * (prefixCount good J : ℝ) at hsum
    linarith only [hJ, hlong, hsum, hh]
  rw [div_mul_eq_mul_div, div_le_iff₀ hA]
  simpa only [mul_comm A] using hn

/-- At most one qualifying anchor lies in any completed gap. -/
theorem positive_single_edge_jump {c : ℕ → ℕ} (hc : StrictMono c)
    {p good : ℕ → Prop} (hp : PositiveLowerFrequency p)
    (htag : ∀ j i, c j ≤ i → i < c (j + 1) → p i → i = c j ∧ good j) :
    PositiveLowerFrequency good := by
  classical
  obtain ⟨d, hd, hm⟩ := eventual_candidate_mass hp hc
  refine ⟨d, hd, ?_⟩
  filter_upwards [hm] with J hJ
  have hb (j : ℕ) : intervalMass (indicator p) (c j) (c (j + 1)) ≤ indicator good j := by
    have hpt (i : ℕ) (hi : i ∈ Finset.Ico (c j) (c (j + 1))) :
        indicator p i ≤ if i = c j then indicator good j else 0 := by
      by_cases hh : p i
      · obtain ⟨he, hg⟩ := htag j i (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2 hh
        rw [ite_eq_left he, show indicator good j = 1 by simp [indicator, hg]]
        exact indicator_le_one _ _
      · simp only [indicator, ite_eq_right hh]
        split_ifs <;> norm_num
    unfold intervalMass
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_eq_single (c j)]
    · simp
    · intro i _ hi
      simp [hi]
    · intro hh
      exact (hh (Finset.mem_Ico.mpr ⟨le_rfl, hc (Nat.lt_succ_self j)⟩)).elim
  have hs := Finset.sum_le_sum (s := Finset.range J) (fun j _ => hb j)
  rw [faceMass_sum hc] at hs
  rw [prefixCount_eq_mass, intervalMass, Nat.Ico_zero_eq_range]
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hc.le_apply) hd.le).trans (hJ.trans hs)

end
end CAFrequency
