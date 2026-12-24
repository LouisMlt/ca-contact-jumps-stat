module

public import PaperIII.ShiftSlab
public import Mathlib.Data.Nat.Totient
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Positivity

open scoped BigOperators
@[expose] public section
namespace PaperIII
noncomputable section

/-- Adjoin the initial shift zero to the vector of noninitial integer shifts. -/
def fullShifts {r : ℕ} (d : Fin r → ℕ) : Fin (r+1) → ℕ := Fin.cons 0 d

def orderedShifts {r : ℕ} (d : Fin r → ℕ) : Prop := StrictMono (fullShifts d)

def orderedShiftBox (r H : ℕ) : Finset (Fin r → Fin (H+1)) := by
  classical
  exact Finset.univ.filter (fun d => orderedShifts (fun j => (d j).val))

theorem mem_orderedShiftBox {r H : ℕ} (d : Fin r → Fin (H+1)) :
    d ∈ orderedShiftBox r H ↔ orderedShifts (fun j => (d j).val) := by
  classical
  simp [orderedShiftBox]

def totientRatio (n : ℕ) : ℝ := (n : ℝ) / n.totient

/-- The singular series, with one residue for each distinct residue class. -/
def tupleSingularSeries {r : ℕ} (d : Fin r → ℕ) : ℝ :=
  ∏' p : Nat.Primes,
    (1 - (((Finset.univ.image (fun i => (fullShifts d i) % p.val)).card : ℝ) / p.val)) /
      (1 - 1 / (p.val : ℝ))^(r+1)

def shiftPairs (r : ℕ) : Finset (Fin (r+1) × Fin (r+1)) :=
  Finset.univ.filter (fun ij => ij.1 < ij.2)

def shiftDifference {r : ℕ} (d : Fin r → ℕ) (ij : Fin (r+1) × Fin (r+1)) : ℕ :=
  fullShifts d ij.2 - fullShifts d ij.1

/-- Lichtman–Teräväinen, Lemma 2.4, for distinct ordered shifts with d₀=0. -/
def TupleSingularSeriesMajorant : Prop :=
  ∀ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ d : Fin r → ℕ, orderedShifts d →
    0 ≤ tupleSingularSeries d ∧ tupleSingularSeries d ≤
      C * ∏ ij ∈ shiftPairs r, (totientRatio (shiftDifference d ij))^(r+1)

/-- Lichtman–Teräväinen, equation (2.6) in Lemma 2.5. -/
def TotientRatioPowerMean : Prop :=
  ∀ A : ℕ, 0 < A → ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ,
    ∑ h ∈ Finset.Icc 1 H, (totientRatio h)^A ≤ C * H

private theorem product_sq_le_sum_power {ι : Type*} (P : Finset ι) (hP : P.Nonempty)
    {w : ι → ℝ} (hw : ∀ i ∈ P, 0 ≤ w i) :
    (∏ i ∈ P, w i)^2 ≤ ∑ i ∈ P, (w i)^(2*P.card) := by
  classical
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image P w hP
  have ht := Finset.prod_le_prod₀ hw (fun i hi => hmax i hi)
  rw [Finset.prod_const] at ht
  calc
    _ ≤ ((w j)^P.card)^2 := pow_le_pow_left₀ (Finset.prod_nonneg hw) ht 2
    _ = (w j)^(2*P.card) := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ _ := Finset.single_le_sum (fun i hi => pow_nonneg (hw i hi) _) hj

private theorem sum_difference_le {H : ℕ} (q : ℕ) {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j) :
    ∑ j : Fin (H+1), (if q < j.val then w (j.val-q) else 0) ≤
      ∑ i ∈ Finset.Icc 1 H, w i := by
  classical
  rw [← Finset.sum_filter]
  apply Finset.sum_le_sum_of_injOn (fun j : Fin (H+1) => j.val-q)
  · intro j hj l hl he
    have h1 := (Finset.mem_filter.mp hj).2
    have h2 := (Finset.mem_filter.mp hl).2
    apply Fin.ext
    dsimp at he
    omega
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    have hh := (Finset.mem_filter.mp hj).2
    exact Finset.mem_Icc.mpr ⟨by omega, by have := j.isLt; omega⟩
  · exact fun j _ => le_rfl
  · exact fun j _ _ => hw j

/-- The elementary pair-difference counting step in (10). Freezing the
other shift coordinates leaves at most one possible value of the last shift
for each positive difference. -/
theorem sum_shift_difference_le {r H : ℕ} (ij : Fin (r+2) × Fin (r+2))
    (hij : ij.1 < ij.2) {w : ℕ → ℝ} (hw : ∀ j, 0 ≤ w j) :
    ∑ x ∈ orderedShiftBox (r+1) H,
      w (shiftDifference (fun j => (x j).val) ij) ≤
        ((H+1 : ℕ) : ℝ)^r * ∑ i ∈ Finset.Icc 1 H, w i := by
  classical
  let O (x : Fin (r+1) → Fin (H+1)) := orderedShifts (fun j => (x j).val)
  let a := ij.1
  let b := ij.2
  have hab : a < b := hij
  have hb : b ≠ 0 := by
    intro he
    rw [he] at hab
    exact Fin.not_lt_zero _ hab
  obtain ⟨j, hj⟩ := Fin.exists_succ_eq_of_ne_zero hb
  let W (x : Fin (r+1) → Fin (H+1)) : ℝ :=
    if O x then w ((x j).val - fullShifts (fun l => (x l).val) a) else 0
  have hsum : ∑ x ∈ orderedShiftBox (r+1) H, w (shiftDifference (fun k => (x k).val) ij) =
      ∑ x : Fin (r+1) → Fin (H+1), W x := by
    unfold orderedShiftBox
    rw [← Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    change w (fullShifts (fun k => (x k).val) b - fullShifts (fun k => (x k).val) a) = _
    rw [← hj]
    rfl
  change _ ≤ _
  rw [hsum]
  let e := Fin.insertNthEquiv (fun _ : Fin (r+1) => Fin (H+1)) j
  have heq : ∑ x : Fin (r+1) → Fin (H+1), W x =
      ∑ z : Fin (H+1) × (Fin r → Fin (H+1)), W (e z) := by
    exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm
  rw [heq, Fintype.sum_prod_type_right]
  let ins (k : Fin (H+1)) (d : Fin r → Fin (H+1)) : Fin (r+1) → Fin (H+1) :=
    Fin.insertNth j k d
  have hfixed (d : Fin r → Fin (H+1)) (k : Fin (H+1)) :
      fullShifts (fun l => (ins k d l).val) a = fullShifts (fun l => (ins 0 d l).val) a := by
    have aux (l : Fin (r+2)) (hl : l < b) :
        fullShifts (fun l => (ins k d l).val) l = fullShifts (fun l => (ins 0 d l).val) l := by
      revert hl
      refine Fin.cases (fun _ => rfl) (fun i hi => ?_) l
      have hne : i ≠ j := by
        intro h
        subst i
        exact lt_irrefl _ (show j.succ < j.succ from hj.symm ▸ hi)
      obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hne
      simp [fullShifts, ins]
    exact aux a hab

  calc
    _ ≤ ∑ _ : Fin r → Fin (H+1), ∑ i ∈ Finset.Icc 1 H, w i := by
      apply Finset.sum_le_sum
      intro d _
      let q := fullShifts (fun l => (ins 0 d l).val) a
      refine (Finset.sum_le_sum (fun k _ => ?_)).trans (sum_difference_le q hw)
      change W (ins k d) ≤ _
      by_cases ho : O (ins k d)
      · have ho' := ho hab
        change fullShifts (fun l => (ins k d l).val) a <
          fullShifts (fun l => (ins k d l).val) b at ho'
        rw [hfixed d k, ← hj] at ho'
        have hql : q < k.val := by simpa only [q, fullShifts, Fin.cons_succ, ins, Fin.insertNth_apply_same] using ho'
        rw [show W (ins k d) = w (k.val - q) by
          unfold W
          rw [ite_eq_left ho, hfixed d k]
          simp [q, ins]]
        rw [ite_eq_left hql]
      · unfold W
        rw [ite_eq_right ho]
        split
        · exact hw _
        · exact le_rfl
    _ = _ := by simp [nsmul_eq_mul]

/-- Equation (10), in the full bounded box with the strictly ordered shift
tuples selected. Only the two stated classical singular-series inputs are
used. -/
theorem tuple_singular_series_second_moment
    (hmajor : TupleSingularSeriesMajorant) (hmean : TotientRatioPowerMean) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ,
      ∑ d ∈ orderedShiftBox (r+1) H,
          (tupleSingularSeries (fun j => (d j).val))^2 ≤ C * ((H+1 : ℕ) : ℝ)^(r+1) := by
  classical
  obtain ⟨C,hC,hCmajor⟩ := hmajor (r+1)
  let P := shiftPairs (r+1)
  have hP : P.Nonempty := by
    refine ⟨(0,Fin.last (r+1)),Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
    exact Fin.mk_lt_mk.mpr (by simp)
  let A := (r+2)*(2*P.card)
  have hA : 0 < A := Nat.mul_pos (by omega) (Nat.mul_pos (by omega) hP.card_pos)
  obtain ⟨D,hD,hDbound⟩ := hmean A hA
  refine ⟨C^2 * (P.card : ℝ) * D, by positivity, fun H => ?_⟩
  let T := orderedShiftBox (r+1) H
  let V (d : Fin (r+1) → Fin (H+1)) (ij : Fin (r+2) × Fin (r+2)) :=
    totientRatio (shiftDifference (fun j => (d j).val) ij)
  have hv (d : Fin (r+1) → Fin (H+1)) (ij : Fin (r+2) × Fin (r+2)) : 0 ≤ V d ij := by
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hu (d : Fin (r+1) → Fin (H+1)) (hd : d ∈ T) :
      (tupleSingularSeries (fun j => (d j).val))^2 ≤ C^2 * ∑ ij ∈ P, (V d ij)^A := by
    have hh := hCmajor (fun j => (d j).val) (mem_orderedShiftBox _ |>.mp hd)
    have hp := product_sq_le_sum_power P hP (w := fun ij => (V d ij)^(r+2))
      (fun ij _ => pow_nonneg (hv d ij) _)
    simp only [← pow_mul] at hp
    have h := pow_le_pow_left₀ hh.1 hh.2 2
    rw [mul_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_left hp (sq_nonneg _))
  change ∑ d ∈ T, (tupleSingularSeries (fun j => (d j).val))^2 ≤ _
  calc
    _ ≤ C^2 * ∑ ij ∈ P, ∑ d ∈ T, (V d ij)^A := by
      have hh := Finset.sum_le_sum hu
      rwa [← Finset.mul_sum, Finset.sum_comm] at hh
    _ ≤ C^2 * ∑ _ ∈ P, (((H+1 : ℕ) : ℝ)^r * (D * H)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply Finset.sum_le_sum
      intro ij hij
      have hi := (Finset.mem_filter.mp hij).2
      exact (sum_shift_difference_le ij hi (w := fun j => (totientRatio j)^A)
        (fun _ => by exact pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _)).trans
        (mul_le_mul_of_nonneg_left (hDbound H) (by positivity))
    _ ≤ _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, pow_succ]
      have h := (Nat.cast_le (α := ℝ)).mpr (Nat.le_succ H)
      have hh := mul_le_mul_of_nonneg_left h
        (show 0 ≤ C^2 * (P.card : ℝ) * D * ((H+1 : ℕ) : ℝ)^r by positivity)
      linarith only [hh]

end
end PaperIII
