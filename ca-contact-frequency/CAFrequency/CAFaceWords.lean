module

public import CAFrequency.GlobalContactPatterns
public import CAFrequency.ContactRootedLimits
import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

open scoped BigOperators

namespace CAFrequency

noncomputable section

/-- `n j` is the number of skipped vertices in face `j`; the length is
`n j + 1`. Extend with lengths one beyond the last prescribed face. -/
def faceCut {r : ℕ} (n : Fin r → ℕ) (j : ℕ) : ℕ :=
  ∑ l ∈ Finset.range j, ((if h : l < r then n ⟨l, h⟩ else 0) + 1)

theorem faceCut_zero {r : ℕ} (n : Fin r → ℕ) : faceCut n 0 = 0 := by simp [faceCut]

theorem faceCut_strictMono {r : ℕ} (n : Fin r → ℕ) : StrictMono (faceCut n) := by
  apply strictMono_nat_of_lt_succ
  intro j
  unfold faceCut
  rw [Finset.sum_range_succ]
  omega

theorem faceCut_succ {r : ℕ} (n : Fin r → ℕ) (j : Fin r) :
    faceCut n (j.val + 1) = faceCut n j.val + (n j + 1) := by
  rw [faceCut, Finset.sum_range_succ, dite_eq_left j.isLt]
  rfl

def faceWordSites {r : ℕ} (n : Fin r → ℕ) : Finset ℕ := Finset.range (faceCut n r + 1)

def faceWordBits {r : ℕ} (n : Fin r → ℕ) (j : ℕ) : Bool :=
  decide (j ∈ (Finset.range (r + 1)).image (faceCut n))

theorem faceWordBits_eq_true {r : ℕ} (n : Fin r → ℕ) (j : ℕ) :
    faceWordBits n j = true ↔ ∃ k ≤ r, faceCut n k = j := by
  simp only [faceWordBits, decide_eq_true_eq, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]

def AdjacentContactIndices (p : ℕ → Prop) (u v : ℕ) : Prop :=
  u < v ∧ p u ∧ p v ∧ ∀ i, u < i → i < v → ¬ p i

theorem contactPattern_faceWord_iff {r : ℕ} (n : Fin r → ℕ) (p : ℕ → Prop) (i : ℕ) :
    contactPattern (faceWordSites n) (faceWordBits n) p i ↔
      p i ∧ ∀ j < r, AdjacentContactIndices p (i + faceCut n j) (i + faceCut n (j + 1)) := by
  have hm := faceCut_strictMono n
  constructor
  · intro h
    have hcut (j : ℕ) (hj : j ≤ r) : p (i + faceCut n j) := by
      apply (h (faceCut n j) (Finset.mem_range.mpr (Nat.lt_succ_of_le (hm.monotone hj)))).mpr
      exact (faceWordBits_eq_true n _).mpr ⟨j, hj, rfl⟩
    refine ⟨by simpa only [faceCut_zero, add_zero] using hcut 0 (Nat.zero_le _), fun j hj =>
      ⟨Nat.add_lt_add_left (hm (Nat.lt_succ_self _)) _, hcut j hj.le, hcut (j + 1) hj, ?_⟩⟩
    intro v hv₁ hv₂ hv
    have hvi : i ≤ v := by omega
    have hvN : v - i < faceCut n r + 1 := by
      have := hm.monotone (show j + 1 ≤ r by omega)
      omega
    have hroot := (h (v - i) (Finset.mem_range.mpr hvN)).mp (by rwa [Nat.add_sub_of_le hvi])
    obtain ⟨b, hb, he⟩ := (faceWordBits_eq_true n _).mp hroot
    have h₁ : faceCut n j < faceCut n b := by omega
    have h₂ : faceCut n b < faceCut n (j + 1) := by omega
    have := hm.lt_iff_lt.mp h₁
    have := hm.lt_iff_lt.mp h₂
    omega
  · rintro ⟨hi, h⟩ t ht
    have ht' : t ≤ faceCut n r := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
    rw [faceWordBits_eq_true]
    constructor
    · intro hp
      obtain ⟨j, hj₁, hj₂⟩ := index_in_contact_gap hm (show faceCut n 0 ≤ t by simp [faceCut_zero])
      by_cases hj : faceCut n j = t
      · exact ⟨j, hm.le_iff_le.mp (hj ▸ ht'), hj⟩
      · have hjr : j < r := by
          by_contra hn
          have := hm.monotone (le_of_not_gt hn)
          omega
        exact ((h j hjr).2.2.2 (i + t) (by omega) (by omega) hp).elim
    · rintro ⟨j, hj, rfl⟩
      cases j with
      | zero => simpa only [faceCut_zero, add_zero] using hi
      | succ j => exact (h j (by omega)).2.2.1

theorem adjacentContactIndices_iff_next {c : ℕ → ℕ} {p : ℕ → Prop}
    (hc : StrictMono c) (hp : ∀ i, p i ↔ ∃ j, c j = i) (j v : ℕ) :
    AdjacentContactIndices p (c j) v ↔ v = c (j + 1) := by
  constructor
  · intro h
    obtain ⟨l, rfl⟩ := (hp v).mp h.2.2.1
    have hjl := hc.lt_iff_lt.mp h.1
    have hl : l = j + 1 := by
      by_contra hn
      exact h.2.2.2 _ (hc (Nat.lt_succ_self _)) (hc (by omega)) ((hp _).mpr ⟨j + 1, rfl⟩)
    rw [hl]
  · rintro rfl
    refine ⟨hc (Nat.lt_succ_self _), (hp _).mpr ⟨j, rfl⟩, (hp _).mpr ⟨j + 1, rfl⟩, ?_⟩
    intro t ht₁ ht₂ ht
    obtain ⟨l, rfl⟩ := (hp t).mp ht
    have := hc.lt_iff_lt.mp ht₁
    have := hc.lt_iff_lt.mp ht₂
    omega

theorem contactPattern_faceWord_at_contact_iff {r : ℕ} (n : Fin r → ℕ) {c : ℕ → ℕ}
    {p : ℕ → Prop} (hc : StrictMono c) (hp : ∀ i, p i ↔ ∃ j, c j = i) (J : ℕ) :
    contactPattern (faceWordSites n) (faceWordBits n) p (c J) ↔
      ∀ j : Fin r, c (J + j.val + 1) - c (J + j.val) = n j + 1 := by
  rw [contactPattern_faceWord_iff]
  constructor
  · rintro ⟨_, h⟩
    have hcut (j : ℕ) : j ≤ r → c (J + j) = c J + faceCut n j := by
      induction j with
      | zero => simp [faceCut_zero]
      | succ j ih =>
        intro hj
        have h' := h j (by omega)
        rw [← ih (by omega)] at h'
        exact (adjacentContactIndices_iff_next hc hp (J + j) _ |>.mp h').symm
    intro j
    rw [Nat.add_assoc, hcut _ j.isLt, hcut _ j.isLt.le, faceCut_succ n j]
    omega
  · intro h
    have hcut (j : ℕ) : j ≤ r → c (J + j) = c J + faceCut n j := by
      induction j with
      | zero => simp [faceCut_zero]
      | succ j ih =>
        intro hj
        let l : Fin r := ⟨j, by omega⟩
        have he := Nat.sub_add_cancel (hc.monotone (Nat.le_succ (J + j)))
        change c (J + j + 1) - c (J + j) + c (J + j) = _ at he
        rw [show c (J + j + 1) - c (J + j) = n l + 1 from h l, ih (by omega)] at he
        rw [show faceCut n (j + 1) = faceCut n j + (n l + 1) from faceCut_succ n l]
        change c (J + (j + 1)) = _
        rw [← Nat.add_assoc J j 1]
        change c ((J + j).succ) = _
        omega
    refine ⟨(hp (c J)).mpr ⟨J, rfl⟩, fun j hj => ?_⟩
    rw [← hcut _ hj.le, ← hcut _ hj]
    exact (adjacentContactIndices_iff_next hc hp (J + j) _).mpr (by rw [Nat.add_assoc])

end

end CAFrequency
