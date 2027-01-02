module

public import CAFrequency.CAWindowTruncation
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Prod

@[expose] public section

open scoped BigOperators

namespace CAFrequency

noncomputable section

def primePairBases (X h : ℕ) : Finset ℕ :=
  (Finset.range (X + 1)).filter (fun p => p.Prime ∧ (p + h).Prime ∧ p + h ≤ X)

def weightedPrimePairs (X h : ℕ) : ℝ :=
  ∑ p ∈ primePairBases X h, Real.log (p : ℝ) * Real.log (p + h : ℕ)

def primeWindowCount (s H : ℕ) : ℕ := (integerWindowPrimes s H).card

def primesAtMost (X : ℕ) : Finset ℕ := (Finset.range (X + 1)).filter Nat.Prime

theorem primeWindowCount_first_moment_bounds (X H : ℕ) :
    (H : ℝ) * (((primesAtMost X).card : ℝ) - H) ≤ ∑ s ∈ Finset.range X, (primeWindowCount s H : ℝ) ∧
    (∑ s ∈ Finset.range X, (primeWindowCount s H : ℝ)) ≤ (H : ℝ) * ((primesAtMost (X + H)).card : ℝ) := by
  let F := (Finset.range X).sigma (fun s => integerWindowPrimes s H)
  have hF {u : Σ _ : ℕ, ℕ} (hu : u ∈ F) : u.1 < X ∧ u.1 < u.2 ∧ u.2 ≤ u.1 + H ∧ u.2.Prime := by
    have h := Finset.mem_sigma.mp hu
    have h' := Finset.mem_filter.mp h.2
    exact ⟨Finset.mem_range.mp h.1, (Finset.mem_Ioc.mp h'.1).1, (Finset.mem_Ioc.mp h'.1).2, h'.2⟩
  let hi (u : Σ _ : ℕ, ℕ) : ℕ × ℕ := (u.2, u.2 - u.1 - 1)
  let U := (primesAtMost (X + H)) ×ˢ Finset.range H
  have hhi : Set.MapsTo hi (↑F : Set (Σ _ : ℕ, ℕ)) (↑U : Set (ℕ × ℕ)) := by
    intro u hu
    obtain ⟨hs, hp₁, hp₂, hp⟩ := hF hu
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [hi]; omega), hp⟩,
      Finset.mem_range.mpr (by dsimp [hi]; omega)⟩
  have hhiInj : Set.InjOn hi (↑F : Set (Σ _ : ℕ, ℕ)) := by
    rintro ⟨s, p⟩ h₁ ⟨s', p'⟩ h₂ h
    have hA := (hF h₁).2.1
    have hB := (hF h₂).2.1
    have hP := congrArg Prod.fst h
    have hQ := congrArg Prod.snd h
    dsimp [hi] at hP hQ hA hB
    have hs : s = s' := by omega
    subst s'; subst p'; rfl
  have hU := Finset.card_le_card_of_injOn hi hhi hhiInj
  change F.card ≤ U.card at hU
  simp only [F, U, Finset.card_sigma, Finset.card_product, Finset.card_range] at hU
  let A := (primesAtMost X).filter (H ≤ ·)
  let T := A ×ˢ Finset.range H
  let lo (v : ℕ × ℕ) : Σ _ : ℕ, ℕ := ⟨v.1 - v.2 - 1, v.1⟩
  have hA {v : ℕ × ℕ} (hv : v ∈ T) : H ≤ v.1 ∧ v.1 ≤ X ∧ v.1.Prime ∧ v.2 < H := by
    obtain ⟨h, hg⟩ := Finset.mem_product.mp hv
    obtain ⟨hm, hH⟩ := Finset.mem_filter.mp h
    obtain ⟨hm', hP⟩ := Finset.mem_filter.mp hm
    exact ⟨hH, Nat.le_of_lt_succ (Finset.mem_range.mp hm'), hP, Finset.mem_range.mp hg⟩
  have hlo : Set.MapsTo lo (↑T : Set (ℕ × ℕ)) (↑F : Set (Σ _ : ℕ, ℕ)) := by
    intro v hv
    obtain ⟨hH, hX, hp, hd⟩ := hA hv
    exact Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (by dsimp [lo]; omega), Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨by dsimp [lo]; omega, by dsimp [lo]; omega⟩, hp⟩⟩
  have hloInj : Set.InjOn lo (↑T : Set (ℕ × ℕ)) := by
    rintro ⟨p, d⟩ h₁ ⟨p', d'⟩ h₂ h
    have hA₁ := hA h₁
    have hA₂ := hA h₂
    have hP := congrArg (fun u : Σ _ : ℕ, ℕ => u.2) h
    have hD := congrArg Sigma.fst h
    dsimp [lo] at hP hD hA₁ hA₂
    have hd : d = d' := by omega
    subst p'; subst d'; rfl
  have hL := Finset.card_le_card_of_injOn lo hlo hloInj
  change T.card ≤ F.card at hL
  simp only [T, F, Finset.card_product, Finset.card_range, Finset.card_sigma] at hL
  have hl : (A.card : ℝ) * H ≤ ∑ s ∈ Finset.range X, (primeWindowCount s H : ℝ) := by
    unfold primeWindowCount
    exact_mod_cast hL
  have hA' : ((primesAtMost X).card : ℝ) - H ≤ A.card := by
    have he := Finset.card_filter_add_card_filter_not (s := primesAtMost X) (p := (H ≤ ·))
    have hbad : ((primesAtMost X).filter (fun p => ¬ H ≤ p)).card ≤ H := by
      simpa only [Finset.card_range] using Finset.card_le_card (t := Finset.range H)
        (fun p hp => Finset.mem_range.mpr (lt_of_not_ge (Finset.mem_filter.mp hp).2))
    change A.card + ((primesAtMost X).filter (fun p => ¬ H ≤ p)).card = _ at he
    have hl := (show (primesAtMost X).card ≤ A.card + H by omega)
    have : ((primesAtMost X).card : ℝ) ≤ A.card + H := by exact_mod_cast hl
    linarith
  refine ⟨?_, ?_⟩
  · rw [mul_comm (H : ℝ)]
    exact (mul_le_mul_of_nonneg_right hA' (Nat.cast_nonneg _)).trans hl
  · unfold primeWindowCount
    rw [mul_comm (H : ℝ)]
    exact_mod_cast hU

def increasingPrimePairs (s H : ℕ) : Finset (ℕ × ℕ) :=
  ((integerWindowPrimes s H) ×ˢ (integerWindowPrimes s H)).filter (fun p => p.1 < p.2)

private theorem primeWindowCount_sq (s H : ℕ) : primeWindowCount s H ^ 2 =
    primeWindowCount s H + 2 * (increasingPrimePairs s H).card := by
  rw [increasingPrimePairs, Finset.card_product_filter_lt, Nat.choose_two_right]
  let n := primeWindowCount s H
  change n ^ 2 = n + 2 * (n * (n - 1) / 2)
  rw [Nat.mul_div_cancel' n.even_mul_pred_self.two_dvd, sq]
  cases n with
  | zero => simp
  | succ n => simp only [Nat.succ_sub_one]; ring

/-- Each strictly increasing pair of primes at distance `h` has at most
`H-h` possible starts in a window of width `H`. Ordered pairs contribute the
separate factor of two in the factorial second moment. -/
theorem primeWindowCount_sq_sum_le (X H : ℕ) :
    (∑ s ∈ Finset.range X, (primeWindowCount s H : ℝ) ^ 2) ≤
      (∑ s ∈ Finset.range X, (primeWindowCount s H : ℝ)) +
        2 * ∑ h ∈ Finset.Ico 1 H, ((H - h : ℕ) : ℝ) * ((primePairBases (X + H) h).card : ℝ) := by
  let P := (Finset.range X).sigma (fun s => increasingPrimePairs s H)
  let Q := (Finset.Ico 1 H).sigma (fun h => (primePairBases (X + H) h) ×ˢ Finset.range (H - h))
  let f (v : Σ _ : ℕ, ℕ × ℕ) : Σ _ : ℕ, ℕ × ℕ :=
    ⟨v.2.2 - v.2.1, (v.2.1, v.2.1 - v.1 - 1)⟩
  have hmem {v : Σ _ : ℕ, ℕ × ℕ} (hv : v ∈ P) :
      v.1 < X ∧ v.1 < v.2.1 ∧ v.2.1 < v.2.2 ∧ v.2.2 ≤ v.1 + H ∧
        v.2.1.Prime ∧ v.2.2.Prime := by
    have h := Finset.mem_sigma.mp hv
    have h' := Finset.mem_filter.mp h.2
    have h'' := Finset.mem_product.mp h'.1
    have hL := Finset.mem_filter.mp h''.1
    have hR := Finset.mem_filter.mp h''.2
    exact ⟨Finset.mem_range.mp h.1, (Finset.mem_Ioc.mp hL.1).1, h'.2,
      (Finset.mem_Ioc.mp hR.1).2, hL.2, hR.2⟩
  have hmap : Set.MapsTo f (↑P : Set (Σ _ : ℕ, ℕ × ℕ)) (↑Q : Set (Σ _ : ℕ, ℕ × ℕ)) := by
    intro v hv
    obtain ⟨hX, h₁, h₂, hH, hp, hq⟩ := hmem hv
    apply Finset.mem_sigma.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨by dsimp [f]; omega, by dsimp [f]; omega⟩, ?_⟩
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [f]; omega), hp, ?_, by dsimp [f]; omega⟩,
      Finset.mem_range.mpr (by dsimp [f]; omega)⟩
    convert hq using 1
    dsimp [f]
    omega
  have hinj : Set.InjOn f (↑P : Set (Σ _ : ℕ, ℕ × ℕ)) := by
    rintro ⟨s, p, q⟩ h₁ ⟨s', p', q'⟩ h₂ h
    obtain ⟨_, hl, hg, _, _, _⟩ := hmem h₁
    obtain ⟨_, hl', hg', _, _, _⟩ := hmem h₂
    have he := congrArg Sigma.fst h
    have hp := congrArg (fun v : Σ _ : ℕ, ℕ × ℕ => v.2.1) h
    have hs := congrArg (fun v : Σ _ : ℕ, ℕ × ℕ => v.2.2) h
    dsimp [f] at he hp hs hl hg hl' hg'
    have hq : q = q' := by omega
    have hs' : s = s' := by omega
    subst s'; subst p'; subst q'
    rfl
  have hb := Finset.card_le_card_of_injOn f hmap hinj
  change P.card ≤ Q.card at hb
  simp only [P, Q, Finset.card_sigma, Finset.card_product, Finset.card_range] at hb
  have hb' : (∑ s ∈ Finset.range X, ((increasingPrimePairs s H).card : ℝ)) ≤
      ∑ h ∈ Finset.Ico 1 H, ((primePairBases (X + H) h).card : ℝ) * ((H - h : ℕ) : ℝ) := by
    exact_mod_cast hb
  have hsq (s : ℕ) : (primeWindowCount s H : ℝ) ^ 2 = (primeWindowCount s H : ℝ) +
      2 * ((increasingPrimePairs s H).card : ℝ) := by exact_mod_cast primeWindowCount_sq s H
  simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (by simpa only [mul_comm] using hb') (by norm_num)) _

/-- Trim small primes explicitly in the conversion from log weights to
ordinary pair counts. The same cutoff applies to every shift. -/
theorem primePairBases_card_le_of_weighted (X h M : ℕ) (hM : 1 < M) :
    ((primePairBases X h).card : ℝ) ≤ (M : ℝ) + weightedPrimePairs X h / Real.log (M : ℝ) ^ 2 := by
  let S := primePairBases X h
  let G := S.filter (M ≤ ·)
  have hm := Real.log_pos (show (1 : ℝ) < M by exact_mod_cast hM)
  have hpart : S.card ≤ M + G.card := by
    rw [← Finset.card_filter_add_card_filter_not (s := S) (p := (M ≤ ·))]
    have hb : (S.filter (fun p => ¬ M ≤ p)).card ≤ M := by
      simpa only [Finset.card_range] using Finset.card_le_card (t := Finset.range M)
        (fun p hp => Finset.mem_range.mpr (lt_of_not_ge (Finset.mem_filter.mp hp).2))
    change G.card + (S.filter (fun p => ¬ M ≤ p)).card ≤ M + G.card
    omega
  have hG : (G.card : ℝ) ≤ weightedPrimePairs X h / Real.log (M : ℝ) ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hm)).mpr
    have hw (p : ℕ) (hp : p ∈ G) : Real.log (M : ℝ) ^ 2 ≤ Real.log (p : ℝ) * Real.log (p + h : ℕ) := by
      have h₁ := Finset.mem_filter.mp hp
      have hMp : (M : ℝ) ≤ p := by exact_mod_cast h₁.2
      have hph : (p : ℝ) ≤ (p + h : ℕ) := by exact_mod_cast Nat.le_add_right p h
      have hp0 : 0 < (p : ℝ) := (show (0 : ℝ) < M by exact_mod_cast (show 0 < M by omega)).trans_le hMp
      have hl := Real.log_le_log (show (0 : ℝ) < M by exact_mod_cast (show 0 < M by omega)) hMp
      rw [sq]
      exact mul_le_mul hl (hl.trans (Real.log_le_log hp0 hph)) hm.le (hm.le.trans hl)
    have hsum := Finset.sum_le_sum hw
    simp only [Finset.sum_const, nsmul_eq_mul] at hsum
    refine hsum.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_)
    intro p hp _
    have hp' := (Finset.mem_filter.mp hp).2.1
    exact mul_nonneg (Real.log_nonneg (by exact_mod_cast hp'.one_lt.le))
      (Real.log_nonneg (by exact_mod_cast (hp'.one_lt.le.trans (Nat.le_add_right p h))))
  exact (show (S.card : ℝ) ≤ (M : ℝ) + G.card by exact_mod_cast hpart).trans (add_le_add_right hG _)

/-- Cauchy--Schwarz on the nonempty starts. -/
theorem primeWindowCount_sum_sq_le_nonempty_mul_second (X H : ℕ) :
    (∑ s ∈ Finset.range X, (primeWindowCount s H : ℝ)) ^ 2 ≤
      ((nonemptyPrimeStarts X H).card : ℝ) * ∑ s ∈ Finset.range X, (primeWindowCount s H : ℝ) ^ 2 := by
  let G := nonemptyPrimeStarts X H
  have hsub : G ⊆ Finset.range X := Finset.filter_subset _ _
  have h (s : ℕ) (hs : s ∉ G) (hX : s ∈ Finset.range X) : primeWindowCount s H = 0 := by
    apply Finset.card_eq_zero.mpr
    exact Finset.not_nonempty_iff_eq_empty.mp (fun h => hs (Finset.mem_filter.mpr ⟨hX, h⟩))
  have h₁ : (∑ s ∈ G, (primeWindowCount s H : ℝ)) = ∑ s ∈ Finset.range X, (primeWindowCount s H : ℝ) := by
    apply Finset.sum_subset hsub
    intro s hX hs
    simp only [h s hs hX, Nat.cast_zero]
  have h₂ : (∑ s ∈ G, (primeWindowCount s H : ℝ) ^ 2) = ∑ s ∈ Finset.range X, (primeWindowCount s H : ℝ) ^ 2 := by
    apply Finset.sum_subset hsub
    intro s hX hs
    simp only [h s hs hX, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0)]
  have hsq := Finset.sum_mul_sq_le_sq_mul_sq G (fun _ => (1 : ℝ)) (fun s => (primeWindowCount s H : ℝ))
  simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, h₁, h₂] using hsq

end

end CAFrequency
