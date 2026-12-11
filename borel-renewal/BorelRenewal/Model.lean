module

public import BorelRenewal.Factorization
public import BorelRenewal.Partition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set

@[expose] public section

namespace BorelRenewal

/-- The integrated model with slope indices starting at zero, so that
`S t` is the slope from vertex t to vertex t+1. -/
def IntegratedWalk (δ : ℝ) (E S Z : ℕ → ℝ) : Prop :=
  ∀ t, S (t + 1) = S t + δ - E t ∧ Z (t + 1) = Z t + S t

/-- In the bilateral model, the manuscript labels the slope to vertex i by i. -/
def BilateralIntegratedWalk (δ : ℝ) (E S Z : ℤ → ℝ) : Prop :=
  S 0 = 0 ∧ Z 0 = 0 ∧
    ∀ i, S i - S (i - 1) = δ - E i ∧ Z i - Z (i - 1) = S i

theorem integratedWalk_restrict {δ : ℝ} {E S Z : ℕ → ℝ}
    (hw : IntegratedWalk δ E S Z) (a n : ℕ) :
    let u : Chart n := fun j => E (a + j.val)
    (∀ t ≤ n, S (a + t) = S a + finiteSlope δ u t) ∧
      ∀ t ≤ n + 1, Z (a + t) = Z a + (t : ℝ) * S a + finitePath δ u t := by
  let u : Chart n := fun j => E (a + j.val)
  have hs : ∀ t ≤ n, S (a + t) = S a + finiteSlope δ u t := by
    intro t
    induction t with
    | zero => simp [finiteSlope]
    | succ t ih =>
      intro ht
      have ht' : t < n := by omega
      rw [Nat.add_succ, (hw (a + t)).1, ih (by omega), finiteSlope, dite_eq_left ht']
      dsimp [u]
      ring
  refine ⟨hs, ?_⟩
  intro t
  induction t with
  | zero => simp [finitePath]
  | succ t ih =>
    intro ht
    rw [Nat.add_succ, (hw (a + t)).2, ih (by omega), hs t (by omega),
      finitePath, Nat.cast_succ]
    ring

/-- Internal exponentials read in order from the original slope walk. -/
def internalOf {k : ℕ} (n : Fin (k + 1) → ℕ) (cut : ℕ → ℕ) (E : ℕ → ℝ) : Blocks n :=
  fun b i => E (cut b.val + i.val)

/-- The omitted exponential between each pair of adjacent blocks. -/
def boundaryOf (k : ℕ) (cut : ℕ → ℕ) (E : ℕ → ℝ) : Chart k :=
  fun b => E (cut (b.val + 1) - 1)

theorem partitionEvent_iff_chordPartition {k : ℕ} (n : Fin (k + 1) → ℕ)
    {δ : ℝ} {E S Z : ℕ → ℝ} (hw : IntegratedWalk δ E S Z)
    (cut : ℕ → ℕ) (h0 : cut 0 = 0) (hmono : StrictMono cut)
    (hlen : ∀ b : Fin (k + 1), cut (b.val + 1) = cut b.val + n b + 1)
    (hnonneg : ∀ t, 0 ≤ E t) :
    (internalOf n cut E, boundaryOf k cut E) ∈ partitionEvent n δ ↔
      ChordPartition Z cut (k + 1) := by
  let u := internalOf n cut E
  have hs (b : Fin (k + 1)) := (integratedWalk_restrict hw (cut b.val) (n b)).1
  have hz (b : Fin (k + 1)) := (integratedWalk_restrict hw (cut b.val) (n b)).2
  have hmean (b : Fin (k + 1)) :
      blockSlope Z cut b.val = S (cut b.val) + meanSlope δ (u b) := by
    have hp := hz b (n b + 1) le_rfl
    change Z (cut b.val + (n b + 1)) = Z (cut b.val) +
      ((n b + 1 : ℕ) : ℝ) * S (cut b.val) + finitePath δ (u b) (n b + 1) at hp
    rw [blockSlope, hlen b, Nat.add_assoc, hp]
    have hcoef : (((cut b.val + (n b + 1) : ℕ) : ℝ) - (cut b.val : ℝ)) =
        ((n b + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hcoef]
    unfold meanSlope
    change _ = S (cut b.val) + finitePath δ (u b) (n b + 1) / _
    field_simp
    ring
  have hdrop (b : Fin k) : boundaryShift δ u b < boundaryOf k cut E b ↔
      blockSlope Z cut (b.val + 1) < blockSlope Z cut b.val := by
    have hs' := hs b.castSucc (n b.castSucc) le_rfl
    have he : cut (b.val + 1) = cut b.val + n b.castSucc + 1 := hlen b.castSucc
    have hs'' := (hw (cut (b.val + 1) - 1)).1
    have ht : cut (b.val + 1) - 1 = cut b.val + n b.castSucc := by omega
    have ht' : cut b.val + n b.castSucc + 1 = cut (b.val + 1) := he.symm
    change S (cut b.val + n b.castSucc) =
      S (cut b.val) + finiteSlope δ (u b.castSucc) (n b.castSucc) at hs'
    rw [ht, ht', hs'] at hs''
    have h0' : finiteSlope δ (u b.succ) 0 = 0 := rfl
    have hm1 : blockSlope Z cut b.val =
        S (cut b.val) + meanSlope δ (u b.castSucc) := hmean b.castSucc
    have hm2 : blockSlope Z cut (b.val + 1) =
        S (cut (b.val + 1)) + meanSlope δ (u b.succ) := hmean b.succ
    rw [hm1, hm2, hs'']
    simp only [boundaryShift, boundaryOf, firstResidual, lastResidual, h0', ht]
    constructor <;> intro h <;> linarith only [h]
  have hlocal (b : Fin (k + 1)) :
      chordDominates δ (u b) ↔
        ∀ t ∈ Icc (cut b.val) (cut (b.val + 1)), Z t ≤ blockChord Z cut b.val t := by
    have he (j : ℕ) (hj : j ≤ n b + 1) :
        Z (cut b.val + j) ≤ blockChord Z cut b.val (cut b.val + j : ℕ) ↔
          finitePath δ (u b) j ≤ (j : ℝ) * meanSlope δ (u b) := by
      rw [hz b j hj, blockChord, hmean b]
      change Z (cut b.val) + (j : ℝ) * S (cut b.val) + finitePath δ (u b) j ≤
        Z (cut b.val) + (((cut b.val + j : ℕ) : ℝ) - cut b.val) *
          (S (cut b.val) + meanSlope δ (u b)) ↔ _
      push_cast
      have hm : ((cut b.val : ℝ) + (j : ℝ) - cut b.val) *
          (S (cut b.val) + meanSlope δ (u b)) =
          (j : ℝ) * S (cut b.val) + (j : ℝ) * meanSlope δ (u b) := by ring
      rw [hm]
      constructor <;> intro h <;> linarith only [h]
    constructor
    · intro h t ht
      have ht0 := ht.1
      have ht1 := ht.2
      rw [hlen b] at ht1
      let j := t - cut b.val
      have hrep : cut b.val + j = t := by dsimp [j]; omega
      have hj : j ≤ n b + 1 := by omega
      rw [← hrep]
      apply (he j hj).2
      by_cases hj0 : j = 0
      · simp [hj0, finitePath]
      · by_cases hjm : j = n b + 1
        · rw [hjm]
          unfold meanSlope
          field_simp
          exact le_rfl
        · let i : Fin (n b) := ⟨j - 1, by omega⟩
          have hij : i.val + 1 = j := by dsimp [i]; omega
          simpa only [hij] using h i
    · intro h i
      apply (he (i.val + 1) (by omega)).1
      apply h
      rw [mem_Icc, hlen b]
      omega
  change ((∀ b, u b ∈ residualPolytope (n b) δ) ∧
    ∀ b, boundaryShift δ u b < boundaryOf k cut E b) ↔ _
  simp_rw [residualPolytope_iff_chordDominates, hdrop, hlocal]
  constructor
  · rintro ⟨hl, hd⟩
    refine ⟨h0, hmono, fun i hi => hd ⟨i, by omega⟩, fun i hi => ?_⟩
    exact (hl ⟨i, hi⟩).2
  · rintro ⟨_, _, hd, hl⟩
    exact ⟨fun b => ⟨fun _ => hnonneg _, hl b.val b.isLt⟩,
      fun b => hd b.val (by omega)⟩

end BorelRenewal
