module

public import PaperIII.ShiftMoments
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Fin.Tuple

@[expose] public section
open scoped BigOperators
namespace PaperIII
noncomputable section

/-- The nonzero shifts in the box are pairwise distinct and may be
listed in any order. -/
def distinctShiftBox (r H : ℕ) : Finset (Fin r → Fin (H+1)) := by
  classical
  exact Finset.univ.filter (fun d => Function.Injective d ∧ ∀ j, 0 < (d j).val)

theorem tupleSingularSeries_comp_perm {r : ℕ} (d : Fin r → ℕ) (e : Equiv.Perm (Fin r)) :
    tupleSingularSeries (d ∘ e) = tupleSingularSeries d := by
  classical
  unfold tupleSingularSeries
  congr with p
  have hr : (Finset.univ.image (fun i => (fullShifts (d ∘ e) i) % p.val)) =
      Finset.univ.image (fun i => (fullShifts d i) % p.val) := by
    ext b
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i,hi⟩
      induction i using Fin.cases with
      | zero => exact ⟨0,hi⟩
      | succ j => exact ⟨(e j).succ,hi⟩
    · rintro ⟨i,hi⟩
      induction i using Fin.cases with
      | zero => exact ⟨0,hi⟩
      | succ j =>
        refine ⟨(e.symm j).succ,?_⟩
        simpa only [fullShifts, Fin.cons_succ, Function.comp_apply, Equiv.apply_symm_apply] using hi
  rw [hr]

private theorem mem_image_permutations_of_distinct {r H : ℕ} {d : Fin r → Fin (H+1)}
    (hd : d ∈ distinctShiftBox r H) :
    d ∈ ((Finset.univ : Finset (Equiv.Perm (Fin r))).product (orderedShiftBox r H)).image
      (fun p => p.2 ∘ p.1) := by
  classical
  obtain ⟨hdinj,hdpos⟩ := (Finset.mem_filter.mp hd).2
  let S := Finset.univ.image d
  have hcard : S.card = r := by simp [S, Finset.card_image_of_injective _ hdinj]
  let d' : Fin r → Fin (H+1) := S.orderEmbOfFin hcard
  have hd' : d' ∈ orderedShiftBox r H := by
    apply (mem_orderedShiftBox _).mpr
    apply Fin.strictMono_cons.mpr
    refine ⟨fun i => ?_,fun i j h => (S.orderEmbOfFin hcard).strictMono h⟩
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (S.orderEmbOfFin_mem hcard i)
    change 0 < (S.orderEmbOfFin hcard i).val
    rw [← hj]
    exact hdpos j
  have hpre (i : Fin r) : ∃ j, d' j = d i := by
    have h : d i ∈ S := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    change d i ∈ (↑S : Set (Fin (H+1))) at h
    rwa [← Finset.range_orderEmbOfFin S hcard] at h
  choose f hf using hpre
  have hinj : Function.Injective f := fun i j he => hdinj ((hf i).symm.trans ((congrArg d' he).trans (hf j)))
  let e := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  exact Finset.mem_image.mpr ⟨(e,d'),Finset.mem_product.mpr ⟨Finset.mem_univ _,hd'⟩,funext hf⟩

/-- Equation (10) with all orderings of the distinct shifts. The finite
permutation factor is absorbed in the constant for the fixed tuple order. -/
theorem tuple_singular_series_second_moment_all_orderings
    (hmajor : TupleSingularSeriesMajorant) (hmean : TotientRatioPowerMean) {r : ℕ} (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℕ,
      ∑ d ∈ distinctShiftBox r H, (tupleSingularSeries (fun j => (d j).val))^2 ≤
        C * (H : ℝ)^r := by
  classical
  obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  obtain ⟨C,hC,hbound⟩ := tuple_singular_series_second_moment hmajor hmean s
  let B : ℝ := ((s+1).factorial : ℝ)
  refine ⟨B*C*2^(s+1),by positivity,fun H => ?_⟩
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · have he : distinctShiftBox (s+1) 0 = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro d hd
      have h := (Finset.mem_filter.mp hd).2.2 0
      have h₀ := (d 0).isLt
      omega
    simp [he]
  let w (d : Fin (s+1) → Fin (H+1)) := (tupleSingularSeries (fun j => (d j).val))^2
  let T := orderedShiftBox (s+1) H
  let S := (Finset.univ : Finset (Equiv.Perm (Fin (s+1)))).product T
  let π (p : Equiv.Perm (Fin (s+1)) × (Fin (s+1) → Fin (H+1))) := p.2 ∘ p.1
  change ∑ d ∈ distinctShiftBox (s+1) H, w d ≤ _
  calc
    _ ≤ ∑ d ∈ S.image π, w d :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun _ hd => mem_image_permutations_of_distinct hd)
        (fun _ _ _ => sq_nonneg _)
    _ ≤ ∑ p ∈ S, w (π p) := Finset.sum_image_le_of_nonneg (fun _ _ => sq_nonneg _)
    _ = B * ∑ d ∈ T, w d := by
      change (∑ p ∈ (Finset.univ : Finset (Equiv.Perm (Fin (s+1)))).product T, w (π p)) = _
      rw [Finset.product_eq_sprod,Finset.sum_product (Finset.univ : Finset (Equiv.Perm (Fin (s+1)))) T
        (fun p => w (π p))]
      have he (e : Equiv.Perm (Fin (s+1))) (d : Fin (s+1) → Fin (H+1)) : w (π (e,d)) = w d := by
        change (tupleSingularSeries ((fun j => (d j).val) ∘ e))^2 = _
        rw [tupleSingularSeries_comp_perm]
      simp only [he,Finset.sum_const, nsmul_eq_mul,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,B]
    _ ≤ B * (C * ((H+1 : ℕ) : ℝ)^(s+1)) := mul_le_mul_of_nonneg_left (hbound H) (by positivity)
    _ ≤ _ := by
      have h : ((H+1 : ℕ) : ℝ) ≤ 2*(H : ℝ) := by
        exact_mod_cast (show H+1 ≤ 2*H by omega)
      calc
        _ ≤ B * (C * (2*(H : ℝ))^(s+1)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _) hC) (by positivity)
        _ = _ := by simp only [mul_pow,Nat.succ_eq_add_one]; ring

end
end PaperIII
