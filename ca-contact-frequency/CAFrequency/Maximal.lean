module

public import CAFrequency.Shielding
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter
open scoped BigOperators

namespace CAFrequency

noncomputable section

/-- Greedy selection starting at the least marked index. -/
theorem forward_maximal_count {d : ℕ → ℝ} (hd : ∀ i, 0 ≤ d i) {a : ℝ} (ha : 0 ≤ a)
    {N : ℕ} {U : ℕ} (S : Finset ℕ) (hS : S ⊆ Finset.Ico U N)
    (hw : ∀ i ∈ S, ∃ j, i < j ∧ j ≤ N ∧ a * (j - i : ℕ) ≤ intervalMass d i j) :
    a * S.card ≤ intervalMass d U N := by
  classical
  suffices h : ∀ k u : ℕ, N - u = k → ∀ T : Finset ℕ, T ⊆ Finset.Ico u N →
      (∀ i ∈ T, ∃ j, i < j ∧ j ≤ N ∧ a * (j - i : ℕ) ≤ intervalMass d i j) →
      a * T.card ≤ intervalMass d u N from h _ _ rfl _ hS hw
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro u hk T hT hW
    rcases T.eq_empty_or_nonempty with rfl | hn
    · simpa using intervalMass_nonneg hd u N
    let i := T.min' hn
    have hi : i ∈ T := T.min'_mem hn
    have hui := (Finset.mem_Ico.mp (hT hi)).1
    obtain ⟨j, hij, hjN, hw⟩ := hW i hi
    let A := T.filter (fun t => t < j)
    let B := T.filter (fun t => j ≤ t)
    have hB : B ⊆ Finset.Ico j N := by
      intro t ht
      exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp ht).2,
        (Finset.mem_Ico.mp (hT (Finset.mem_filter.mp ht).1)).2⟩
    have hA : A ⊆ Finset.Ico i j := by
      intro t ht
      exact Finset.mem_Ico.mpr ⟨T.min'_le t (Finset.mem_filter.mp ht).1, (Finset.mem_filter.mp ht).2⟩
    have hcard : A.card + B.card = T.card := by
      simpa only [not_lt] using T.card_filter_add_card_filter_not (· < j)
    have hAc : (A.card : ℝ) ≤ (j - i : ℕ) := by
      exact_mod_cast (show A.card ≤ j - i by simpa only [Nat.card_Ico] using Finset.card_le_card hA)
    have hleft : a * A.card ≤ intervalMass d u j :=
      ((mul_le_mul_of_nonneg_left hAc ha).trans hw).trans
        (intervalMass_mono_interval hd hui le_rfl)
    have hright := ih (N - j) (by omega) j rfl B hB
      (fun t ht => hW t (Finset.mem_filter.mp ht).1)
    have hc : (A.card : ℝ) + B.card = T.card := by exact_mod_cast hcard
    rw [← intervalMass_split d (hui.trans hij.le) hjN, ← hc, mul_add]
    exact add_le_add hleft hright

/-- The reversed greedy selection starts at the greatest marked index. -/
theorem backward_maximal_count {d : ℕ → ℝ} (hd : ∀ i, 0 ≤ d i) {a : ℝ} (ha : 0 ≤ a)
    {U N : ℕ} (S : Finset ℕ) (hS : S ⊆ Finset.Ico U N)
    (hw : ∀ i ∈ S, ∃ j, U ≤ j ∧ j ≤ i ∧ a * (i + 1 - j : ℕ) ≤ intervalMass d j (i + 1)) :
    a * S.card ≤ intervalMass d U N := by
  classical
  suffices h : ∀ k n : ℕ, n - U = k → ∀ T : Finset ℕ, T ⊆ Finset.Ico U n →
      (∀ i ∈ T, ∃ j, U ≤ j ∧ j ≤ i ∧ a * (i + 1 - j : ℕ) ≤ intervalMass d j (i + 1)) →
      a * T.card ≤ intervalMass d U n from h _ _ rfl _ hS hw
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro n hk T hT hW
    rcases T.eq_empty_or_nonempty with rfl | hn
    · simpa using intervalMass_nonneg hd U n
    let i := T.max' hn
    have hi : i ∈ T := T.max'_mem hn
    have hin := (Finset.mem_Ico.mp (hT hi)).2
    obtain ⟨j, hUj, hji, hw⟩ := hW i hi
    let A := T.filter (fun t => t < j)
    let B := T.filter (fun t => j ≤ t)
    have hA : A ⊆ Finset.Ico U j := by
      intro t ht
      exact Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp (hT (Finset.mem_filter.mp ht).1)).1,
        (Finset.mem_filter.mp ht).2⟩
    have hB : B ⊆ Finset.Ico j (i + 1) := by
      intro t ht
      exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp ht).2,
        Nat.lt_succ_of_le (T.le_max' t (Finset.mem_filter.mp ht).1)⟩
    have hcard : A.card + B.card = T.card := by
      simpa only [not_lt] using T.card_filter_add_card_filter_not (· < j)
    have hBc : (B.card : ℝ) ≤ (i + 1 - j : ℕ) := by
      exact_mod_cast (show B.card ≤ i + 1 - j by
        simpa only [Nat.card_Ico] using Finset.card_le_card hB)
    have hright : a * B.card ≤ intervalMass d j n :=
      ((mul_le_mul_of_nonneg_left hBc ha).trans hw).trans
        (intervalMass_mono_interval hd le_rfl hin)
    have hleft := ih (j - U) (by omega) j rfl A hA
      (fun t ht => hW t (Finset.mem_filter.mp ht).1)
    have hc : (A.card : ℝ) + B.card = T.card := by exact_mod_cast hcard
    rw [← intervalMass_split d hUj (by omega : j ≤ n), ← hc, mul_add]
    exact add_le_add hleft hright

/-- Only a bounded enlargement of a prefix is needed. Early earlier endpoints
are excluded eventually, separately from the bound on later endpoints. -/
def ReversalEndpointsLocated (s : ℕ → ℝ) : Prop :=
  (∀ U : ℕ, ∀ᶠ i : ℕ in atTop, ∀ j < i, s j ≤ s i → U ≤ j) ∧
  (∃ A : ℕ, 0 < A ∧ ∀ᶠ i : ℕ in atTop, ∀ j > i, s i ≤ s j → j ≤ A * i)

theorem prefixCount_le_initial_add_mass {p : ℕ → Prop} {U N : ℕ} (hUN : U ≤ N) :
    (prefixCount p N : ℝ) ≤ U + intervalMass (indicator p) U N := by
  rw [prefixCount_eq_mass, ← intervalMass_split _ (Nat.zero_le U) hUN]
  have hb := intervalMass_indicator_le p 0 U
  rw [Nat.sub_zero] at hb
  linarith only [hb]

private theorem filtered_count_eq_mass (p : ℕ → Prop) [DecidablePred p] (U N : ℕ) :
    (((Finset.Ico U N).filter p).card : ℝ) = intervalMass (indicator p) U N := by
  classical
  calc
    _ = ∑ i ∈ Finset.Ico U N, (if p i then (1 : ℝ) else 0) := by
      have h : ∀ [d : DecidablePred p], (((Finset.Ico U N).filter p).card : ℝ) =
          ∑ i ∈ Finset.Ico U N, (if p i then (1 : ℝ) else 0) := by
        intro d
        exact Finset.natCast_card_filter p (Finset.Ico U N)
      exact h
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : p i <;> simp [indicator, hi]

/-- Both orientations of the shielding argument. The backward count marks
the last edge of each witness interval and translates the original anchor by one. -/
theorem remoteObstructionsSmall_of_windowDeficits {s g : ℕ → ℝ}
    (hg : ∀ i, 0 ≤ g i) {β η : ℝ} (hη : 0 ≤ η) (hβη : β < η)
    (hrev : LongReversalsCrowded s g β) (hloc : ReversalEndpointsLocated s)
    (hdef : WindowDeficitsSmall g η) : RemoteObstructionsSmall s := by
  classical
  intro ε hε
  let a := (η - β) / 2
  have ha : 0 < a := by dsimp [a]; linarith
  obtain ⟨A, hA, hlocR⟩ := hloc.2
  have hAr : 0 < (A : ℝ) := by exact_mod_cast hA
  obtain ⟨ell, he, hsmall⟩ := hdef (a * ε / (4 * A)) (by positivity)
  obtain ⟨R, hR⟩ := hrev
  obtain ⟨U, hU⟩ := eventually_atTop.1 hR
  obtain ⟨W, hW⟩ := eventually_atTop.1 (hlocR.and (hloc.1 U))
  obtain ⟨B, hB⟩ := exists_nat_gt (2 * η * (ell : ℝ) / (η - β))
  let Q := R + ell + B + 1
  let V := max U (W + 1)
  let d := deficit g η ell
  have hd (i : ℕ) : 0 ≤ d i := deficit_nonneg _ _ _ _
  have hcharge {u v : ℕ} (hu : U ≤ u) (hm : u + Q ≤ v) (hs : s u ≤ s v) :
      a * (v - u : ℕ) ≤ intervalMass d u v := by
    have hscale : 2 * η * (ell : ℝ) ≤ (η - β) * (v - u : ℕ) := by
      have hc : (2 * η * (ell : ℝ)) / (η - β) ≤ ((v - u : ℕ) : ℝ) :=
        hB.le.trans (by exact_mod_cast (show B ≤ v - u by omega))
      simpa only [mul_comm] using (div_le_iff₀ (sub_pos.mpr hβη)).mp hc
    exact crowded_interval_charge hg he (by omega) hscale
      (hU u hu v (by omega) (by omega) hs) hη
  refine ⟨Q, ?_⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 hsmall
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt ((V : ℝ) / (ε / 2))
  refine eventually_atTop.2 ⟨max (max V N₀) N₁, fun N hN => ?_⟩
  have hVN : V ≤ N := by omega
  have hAN : N ≤ A * N := by simpa using Nat.mul_le_mul_right N (show 1 ≤ A by omega)
  have hmax : intervalMass d 0 (A * N) ≤ (a * ε / (4 * A)) * (A * N : ℕ) :=
    hN₀ _ (by omega)
  let Forward (i : ℕ) := ∃ j > i, i + Q ≤ j ∧ s i < s j
  let Backward (i : ℕ) := ∃ j < i, j + Q ≤ i ∧ s j < s i
  let F := (Finset.Ico V N).filter Forward
  let G := (Finset.Ico V N).filter Backward
  have hF : a * F.card ≤ intervalMass d 0 (A * N) := by
    apply forward_maximal_count hd ha.le F
    · intro i hi
      have h := Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1
      exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, h.2.trans_le hAN⟩
    · intro i hi
      obtain ⟨hi, j, hij, hq, hs⟩ := Finset.mem_filter.mp hi
      obtain ⟨hVi, hiN⟩ := Finset.mem_Ico.mp hi
      have hbound := (hW i (by omega)).1 j hij hs.le
      exact ⟨j, hij, hbound.trans (Nat.mul_le_mul_left _ hiN.le), hcharge (by omega) hq hs.le⟩
  let G' := G.image (fun i => i - 1)
  have hcard : G'.card = G.card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj he
    have hVi := (Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1).1
    have hVj := (Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1).1
    change i - 1 = j - 1 at he
    omega
  have hG : a * G.card ≤ intervalMass d 0 (A * N) := by
    rw [← hcard]
    apply backward_maximal_count hd ha.le G'
    · intro i hi
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_Ico.mpr ⟨Nat.zero_le _,
        lt_of_le_of_lt (Nat.sub_le _ _) ((Finset.mem_Ico.mp (Finset.mem_filter.mp hl).1).2.trans_le hAN)⟩
    · intro i hi
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨hl, j, hjl, hq, hs⟩ := Finset.mem_filter.mp hl
      have hVl := (Finset.mem_Ico.mp hl).1
      have he : l - 1 + 1 = l := by omega
      rw [he]
      exact ⟨j, Nat.zero_le _, by omega, hcharge ((hW l (by omega)).2 j hjl hs.le) hq hs.le⟩
  have hcount : intervalMass (indicator (RemoteObstruction s Q)) V N ≤
      (F.card : ℝ) + G.card := by
    rw [show (F.card : ℝ) = intervalMass (indicator Forward) V N from filtered_count_eq_mass _ _ _,
      show (G.card : ℝ) = intervalMass (indicator Backward) V N from filtered_count_eq_mass _ _ _]
    unfold intervalMass
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    by_cases hf : Forward i <;> by_cases hb : Backward i
    all_goals simp [indicator, show RemoteObstruction s Q i ↔ Backward i ∨ Forward i from Iff.rfl, hf, hb]
  have hcut := prefixCount_le_initial_add_mass (p := RemoteObstruction s Q) hVN
  have hVsmall : (V : ℝ) ≤ ε / 2 * N := by
    have hn : (N₁ : ℝ) ≤ N := by exact_mod_cast (show N₁ ≤ N by omega)
    have h := (div_le_iff₀ (show 0 < ε / 2 by positivity)).mp (hN₁.le.trans hn)
    simpa only [mul_comm] using h
  have hmass : intervalMass d 0 (A * N) ≤ a * (ε / 4 * N) := by
    refine hmax.trans_eq ?_
    push_cast
    field_simp
  have hboth : (F.card : ℝ) + G.card ≤ ε / 2 * N := by
    apply le_of_mul_le_mul_left _ ha
    linarith only [hF, hG, hmass, show a * ((F.card : ℝ) + G.card) =
      a * F.card + a * G.card by ring,
      show a * (ε / 2 * (N : ℝ)) = 2 * (a * (ε / 4 * N)) by ring]
  linarith only [hcut, hcount, hVsmall, hboth,
    show ε * (N : ℝ) = 2 * (ε / 2 * N) by ring]

end
end CAFrequency
