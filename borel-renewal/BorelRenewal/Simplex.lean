module

public import BorelRenewal.Sectors
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The ordinary coordinate simplex has volume c^n / n!. -/

open scoped BigOperators ENNReal
open Set MeasureTheory

@[expose] public section

namespace BorelRenewal

def simplex (n : ℕ) (c : ℝ) : Set (Chart n) :=
  {u | (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ c}

theorem measurableSet_simplex (n : ℕ) (c : ℝ) : MeasurableSet (simplex n c) := by
  simp only [simplex, Set.ofPred_and, Set.ofPred_forall]
  exact (MeasurableSet.iInter fun _ => measurableSet_le measurable_const (by fun_prop)).inter
    (measurableSet_le (by fun_prop) measurable_const)

private theorem integral_simplex_slice (n : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    (∫⁻ t in Icc 0 c, ENNReal.ofReal ((c - t) ^ n / n.factorial)) =
      ENNReal.ofReal (c ^ (n + 1) / (n + 1).factorial) := by
  have hC : Continuous (fun t : ℝ => (c - t) ^ n / (n.factorial : ℝ)) := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal hC.integrableOn_Icc]
  · congr 1
    rw [setIntegral_congr_set (Ioc_ae_eq_Icc.symm : Icc (0 : ℝ) c =ᵐ[volume] Ioc 0 c),
      ← intervalIntegral.integral_of_le hc, intervalIntegral.integral_div,
      intervalIntegral.integral_comp_sub_left (fun x : ℝ => x ^ n), sub_self, sub_zero, integral_pow]
    simp only [zero_pow (Nat.succ_ne_zero n), sub_zero, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_succ]
    field_simp [show (n.factorial : ℝ) ≠ 0 by positivity]
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact div_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _) (Nat.cast_nonneg _)

theorem volume_simplex (n : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    volume (simplex n c) = ENNReal.ofReal (c ^ n / n.factorial) := by
  induction n generalizing c with
  | zero =>
    have h : simplex 0 c = univ := by simp [simplex, hc]
    simp [h, volume_pi]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
    let s : Set (ℝ × Chart n) := {p | 0 ≤ p.1 ∧ p.2 ∈ simplex n (c - p.1)}
    have hpre : e ⁻¹' s = simplex (n + 1) c := by
      ext u
      change (0 ≤ u (Fin.last n) ∧
        (∀ i : Fin n, 0 ≤ u ((Fin.last n).succAbove i)) ∧
        ∑ i : Fin n, u ((Fin.last n).succAbove i) ≤ c - u (Fin.last n)) ↔
        (∀ i, 0 ≤ u i) ∧ ∑ i, u i ≤ c
      simp only [Fin.succAbove_last, Fin.sum_univ_castSucc]
      constructor
      · rintro ⟨ht, hu, hsum⟩
        exact ⟨fun i => Fin.lastCases ht hu i, by linarith⟩
      · rintro ⟨hu, hsum⟩
        exact ⟨hu _, fun _ => hu _, by linarith⟩
    have hs : MeasurableSet s := by
      have h := (measurableSet_simplex (n + 1) c)
      rw [← hpre] at h
      simpa [e.surjective.range_eq] using e.measurableEmbedding.measurableSet_preimage.mp h
    have hm := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
    have hsection (t : ℝ) :
        volume (Prod.mk t ⁻¹' s) =
          (Icc 0 c).indicator (fun t => ENNReal.ofReal ((c - t) ^ n / n.factorial)) t := by
      by_cases ht : t ∈ Icc 0 c
      · have h : Prod.mk t ⁻¹' s = simplex n (c - t) := by
          ext u
          exact and_iff_right ht.1
        rw [h, indicator_of_mem ht, ih (sub_nonneg.mpr ht.2)]
      · have h : Prod.mk t ⁻¹' s = ∅ := by
          ext u
          refine iff_false_intro ?_
          rintro ⟨ht', hu, hsum⟩
          exact ht ⟨ht', by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hu i]⟩
        rw [h, measure_empty, indicator_of_notMem ht]
    rw [← hpre, hm.measure_preimage hs.nullMeasurableSet]
    change ((volume : Measure ℝ).prod (volume : Measure (Chart n))) s = _
    rw [Measure.prod_apply hs]
    simp_rw [hsection]
    rw [lintegral_indicator measurableSet_Icc, integral_simplex_slice n hc]

theorem centeredSimplex_eq_preimage {n : ℕ} (δ : ℝ) :
    centeredSimplex n δ = (fun u : Chart n => u + fun _ => δ) ⁻¹'
      simplex n ((n + 1 : ℕ) * δ) := by
  ext u
  change (∀ i, -δ ≤ complete u i) ↔
    (∀ i : Fin n, 0 ≤ u i + δ) ∧ ∑ i : Fin n, (u i + δ) ≤ (↑(n + 1) : ℝ) * δ
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  constructor
  · intro h
    have hlast := h (Fin.last n)
    rw [complete_last] at hlast
    exact ⟨fun i => by linarith [show -δ ≤ u i from by simpa using h i.castSucc],
      by linarith⟩
  · rintro ⟨h, hlast⟩ i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [complete_last]; linarith
    · rw [complete_castSucc]; linarith [h j]

theorem volume_centeredSimplex (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    volume (centeredSimplex n δ) =
      ENNReal.ofReal (((n + 1 : ℕ) * δ) ^ n / n.factorial) := by
  rw [centeredSimplex_eq_preimage, measure_preimage_add_right,
    volume_simplex n (mul_nonneg (Nat.cast_nonneg _) hδ)]

end BorelRenewal
