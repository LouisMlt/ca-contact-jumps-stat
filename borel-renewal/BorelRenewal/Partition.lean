module

public import BorelRenewal.Hull
public import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set

@[expose] public section

namespace BorelRenewal

/-- A least concave majorant on the real interval spanned by the finite integer data. -/
def IsLeastConcaveMajorant (z : ℕ → ℝ) (N : ℕ) (f : ℝ → ℝ) : Prop :=
  ConcaveOn ℝ (Icc 0 (N : ℝ)) f ∧
    (∀ j ≤ N, z j ≤ f j) ∧
    ∀ g : ℝ → ℝ, ConcaveOn ℝ (Icc 0 (N : ℝ)) g →
      (∀ j ≤ N, z j ≤ g j) → ∀ x ∈ Icc 0 (N : ℝ), f x ≤ g x

noncomputable def blockSlope (z : ℕ → ℝ) (cut : ℕ → ℕ) (i : ℕ) : ℝ :=
  (z (cut (i + 1)) - z (cut i)) / ((cut (i + 1) : ℝ) - cut i)

noncomputable def blockChord (z : ℕ → ℝ) (cut : ℕ → ℕ) (i : ℕ) (x : ℝ) : ℝ :=
  z (cut i) + (x - cut i) * blockSlope z cut i

@[simp] theorem blockChord_left (z : ℕ → ℝ) (cut : ℕ → ℕ) (i : ℕ) :
    blockChord z cut i (cut i) = z (cut i) := by simp [blockChord]

theorem blockChord_right (z : ℕ → ℝ) {cut : ℕ → ℕ} (hcut : StrictMono cut) (i : ℕ) :
    blockChord z cut i (cut (i + 1)) = z (cut (i + 1)) := by
  have h : 0 < (cut (i + 1) : ℝ) - cut i :=
    sub_pos.mpr (by exact_mod_cast hcut (Nat.lt_succ_self i))
  unfold blockChord blockSlope
  field_simp
  ring

/-- Strict drops identify distinct maximal pieces once the local chords are majorants. -/
def ChordPartition (z : ℕ → ℝ) (cut : ℕ → ℕ) (K : ℕ) : Prop :=
  cut 0 = 0 ∧ StrictMono cut ∧
    (∀ i, i + 1 < K → blockSlope z cut (i + 1) < blockSlope z cut i) ∧
    ∀ i < K, ∀ j ∈ Icc (cut i) (cut (i + 1)), z j ≤ blockChord z cut i j

private theorem cover_cut {cut : ℕ → ℕ} {K : ℕ} (hK : 0 < K)
    {x : ℝ} (hx : x ∈ Icc (cut 0 : ℝ) (cut K : ℝ)) :
    ∃ i < K, x ∈ Icc (cut i : ℝ) (cut (i + 1) : ℝ) := by
  induction K with
  | zero => omega
  | succ K ih =>
    by_cases hk : x ≤ (cut K : ℝ)
    · by_cases hzero : K = 0
      · exact ⟨K, by omega, by simpa [hzero] using hx⟩
      · obtain ⟨i, hi, hx'⟩ := ih (by omega) ⟨hx.1, hk⟩
        exact ⟨i, by omega, hx'⟩
    · exact ⟨K, by omega, le_of_not_ge hk, hx.2⟩

private theorem chord_step (z : ℕ → ℝ) {cut : ℕ → ℕ} (hcut : StrictMono cut)
    (i : ℕ) (x : ℝ) :
    blockChord z cut (i + 1) x - blockChord z cut i x =
      (x - cut (i + 1)) * (blockSlope z cut (i + 1) - blockSlope z cut i) := by
  have h := blockChord_right z hcut i
  unfold blockChord at h ⊢
  linear_combination -h

private theorem chord_min_on_block {z : ℕ → ℝ} {cut : ℕ → ℕ} {K : ℕ}
    (h : ChordPartition z cut K) {i j : ℕ} (hi : i < K) (hj : j < K)
    {x : ℝ} (hx : x ∈ Icc (cut i : ℝ) (cut (i + 1) : ℝ)) :
    blockChord z cut i x ≤ blockChord z cut j x := by
  rcases le_total i j with hij | hji
  · have hstep (r : ℕ) (hir : i ≤ r) (hr : r + 1 < K) :
        blockChord z cut r x ≤ blockChord z cut (r + 1) x := by
      have hcut : (cut (i + 1) : ℝ) ≤ cut (r + 1) := by
        exact_mod_cast h.2.1.monotone (Nat.succ_le_succ hir)
      have hm := mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (hx.2.trans hcut)) (sub_nonpos.mpr (h.2.2.1 r hr).le)
      linarith only [chord_step z h.2.1 r x, hm]
    have hall : ∀ r, i ≤ r → r < K → blockChord z cut i x ≤ blockChord z cut r x := by
      intro r hir
      induction r, hir using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ r hir ih => exact fun hr => (ih (by omega)).trans (hstep r hir hr)
    exact hall j hij hj
  · have hstep (r : ℕ) (hr : r + 1 ≤ i) :
        blockChord z cut (r + 1) x ≤ blockChord z cut r x := by
      have hcut : (cut (r + 1) : ℝ) ≤ cut i := by
        exact_mod_cast h.2.1.monotone hr
      have hm := mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (hcut.trans hx.1)) (sub_nonpos.mpr (h.2.2.1 r (by omega)).le)
      linarith only [chord_step z h.2.1 r x, hm]
    have hall : ∀ r, j ≤ r → r ≤ i → blockChord z cut r x ≤ blockChord z cut j x := by
      intro r hjr
      induction r, hjr using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ r _ ih => exact fun hr => (hstep r hr).trans (ih (by omega))
    exact hall i hji le_rfl

/-- A chord partition certifies the actual least concave majorant on the entire interval. -/
theorem chordPartition_least_majorant {z : ℕ → ℝ} {cut : ℕ → ℕ} {K : ℕ}
    (hK : 0 < K) (h : ChordPartition z cut K) :
    ∃ f, IsLeastConcaveMajorant z (cut K) f ∧
        ∀ i < K, ∀ x ∈ Icc (cut i : ℝ) (cut (i + 1) : ℝ), f x = blockChord z cut i x := by
  let f (x : ℝ) := (Finset.range K).inf' ⟨0, Finset.mem_range.mpr hK⟩
    (fun i => blockChord z cut i x)
  have hf_le (i : ℕ) (hi : i < K) (x : ℝ) : f x ≤ blockChord z cut i x :=
    Finset.inf'_le _ (Finset.mem_range.mpr hi)
  have heq (i : ℕ) (hi : i < K) (x : ℝ)
      (hx : x ∈ Icc (cut i : ℝ) (cut (i + 1) : ℝ)) : f x = blockChord z cut i x := by
    apply (hf_le i hi x).antisymm
    apply Finset.le_inf'
    intro j hj
    exact chord_min_on_block h hi (Finset.mem_range.mp hj) hx
  have hcover (x : ℝ) (hx : x ∈ Icc 0 (cut K : ℝ)) := by
    apply cover_cut (cut := cut) hK (x := x)
    simpa [h.1] using hx
  refine ⟨f, ⟨⟨convex_Icc _ _, ?_⟩, ?_, ?_⟩, heq⟩
  · intro x _ y _ a b ha hb hab
    change a * f x + b * f y ≤ f (a * x + b * y)
    apply Finset.le_inf'
    intro i hi'
    have hi := Finset.mem_range.mp hi'
    have hlin : blockChord z cut i (a * x + b * y) =
        a * blockChord z cut i x + b * blockChord z cut i y := by
      unfold blockChord
      linear_combination -(z (cut i) - (cut i : ℝ) * blockSlope z cut i) * hab
    rw [hlin]
    exact add_le_add (mul_le_mul_of_nonneg_left (hf_le i hi x) ha)
      (mul_le_mul_of_nonneg_left (hf_le i hi y) hb)
  · intro j hj
    have hj' : (j : ℝ) ∈ Icc 0 (cut K : ℝ) :=
      ⟨Nat.cast_nonneg _, by exact_mod_cast hj⟩
    obtain ⟨i, hi, hji⟩ := hcover j hj'
    rw [heq i hi j hji]
    exact h.2.2.2 i hi j ⟨by exact_mod_cast hji.1, by exact_mod_cast hji.2⟩
  · intro g hg hz x hx
    obtain ⟨i, hi, hxi⟩ := hcover x hx
    rw [heq i hi x hxi]
    have hwidth : 0 < (cut (i + 1) : ℝ) - cut i :=
      sub_pos.mpr (by exact_mod_cast h.2.1 (Nat.lt_succ_self i))
    let b := (x - cut i) / ((cut (i + 1) : ℝ) - cut i)
    have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hxi.1) hwidth.le
    have hb1 : b ≤ 1 := (div_le_iff₀ hwidth).2 (by linarith [hxi.2])
    have hxrep : (1 - b) * (cut i : ℝ) + b * (cut (i + 1) : ℝ) = x := by
      dsimp [b]
      field_simp
      ring
    have hch : blockChord z cut i x = (1 - b) * z (cut i) + b * z (cut (i + 1)) := by
      unfold blockChord blockSlope
      dsimp [b]
      field_simp
      ring
    have hil := h.2.1.monotone (show i ≤ K by omega)
    have hir := h.2.1.monotone (show i + 1 ≤ K by omega)
    have hk (j : ℕ) (hj : j ≤ cut K) : (j : ℝ) ∈ Icc 0 (cut K : ℝ) :=
      ⟨Nat.cast_nonneg _, by exact_mod_cast hj⟩
    have hconc := hg.2 (hk _ hil) (hk _ hir) (sub_nonneg.mpr hb1) hb
      (sub_add_cancel 1 b)
    change (1 - b) * g (cut i) + b * g (cut (i + 1)) ≤ g
      ((1 - b) * (cut i : ℝ) + b * (cut (i + 1) : ℝ)) at hconc
    rw [hxrep] at hconc
    rw [hch]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hz _ hil) (sub_nonneg.mpr hb1))
      (mul_le_mul_of_nonneg_left (hz _ hir) hb)).trans hconc

/-- The given endpoints delimit the maximal affine pieces of the finite upper hull.
Consecutive slopes are strictly ordered, so each listed piece is maximal. -/
def HasSpecifiedFaces (z : ℕ → ℝ) (cut : ℕ → ℕ) (K : ℕ) : Prop :=
  ∃ f, IsLeastConcaveMajorant z (cut K) f ∧
    (∀ i < K, ∀ x ∈ Icc (cut i : ℝ) (cut (i + 1) : ℝ), f x = blockChord z cut i x) ∧
    ∀ i, i + 1 < K → blockSlope z cut (i + 1) < blockSlope z cut i

theorem chordPartition_iff_specifiedFaces {z : ℕ → ℝ} {cut : ℕ → ℕ} {K : ℕ}
    (h0 : cut 0 = 0) (hmono : StrictMono cut) (hK : 0 < K) :
    ChordPartition z cut K ↔ HasSpecifiedFaces z cut K := by
  constructor
  · intro h
    obtain ⟨f, hf, hch⟩ := chordPartition_least_majorant hK h
    exact ⟨f, hf, hch, h.2.2.1⟩
  · rintro ⟨f, hf, hch, hstrict⟩
    refine ⟨h0, hmono, hstrict, fun i hi j hj => ?_⟩
    have hj' : j ≤ cut K := hj.2.trans (hmono.monotone (by omega))
    have hx : (j : ℝ) ∈ Icc (cut i : ℝ) (cut (i + 1) : ℝ) :=
      ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
    rw [← hch i hi _ hx]
    exact hf.2.1 j hj'

end BorelRenewal
