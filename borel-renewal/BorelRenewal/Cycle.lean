module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The centered exponential increment chart has one omitted cyclic coordinate.
The height chart sets the height at the same coordinate to zero. -/

open scoped BigOperators
open Set MeasureTheory

@[expose] public section

namespace BorelRenewal

abbrev Chart (n : ℕ) := Fin n → ℝ

def complete {n : ℕ} (u : Chart n) : Chart (n + 1) :=
  Fin.snoc u (-∑ i, u i)

def anchored {n : ℕ} (x : Chart n) : Chart (n + 1) :=
  Fin.snoc x 0

@[simp] theorem complete_castSucc {n : ℕ} (u : Chart n) (i : Fin n) :
    complete u i.castSucc = u i := Fin.snoc_castSucc _ _ _
@[simp] theorem complete_last {n : ℕ} (u : Chart n) :
    complete u (Fin.last n) = -∑ i, u i := Fin.snoc_last _ _
@[simp] theorem anchored_castSucc {n : ℕ} (x : Chart n) (i : Fin n) :
    anchored x i.castSucc = x i := Fin.snoc_castSucc _ _ _
@[simp] theorem anchored_last {n : ℕ} (x : Chart n) :
    anchored x (Fin.last n) = 0 := Fin.snoc_last _ _

@[simp] theorem sum_complete {n : ℕ} (u : Chart n) : ∑ i, complete u i = 0 := by
  rw [Fin.sum_univ_castSucc]
  simp

theorem complete_restrict {n : ℕ} (u : Chart (n + 1)) (h : ∑ i, u i = 0) :
    complete (fun i : Fin n => u i.castSucc) = u := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.sum_univ_castSucc] at h
    simp only [complete_last]
    linarith
  · simp

def next (n : ℕ) : Equiv.Perm (Fin (n + 1)) := finRotate (n + 1)

def lap {n : ℕ} (x : Chart (n + 1)) (i : Fin (n + 1)) : ℝ :=
  2 * x i - x (next n i) - x ((next n).symm i)

theorem sum_lap {n : ℕ} (x : Chart (n + 1)) : ∑ i, lap x i = 0 := by
  simp only [lap, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [(next n).sum_comp, (next n).symm.sum_comp] <;> try simp
  ring

def slopeMap (n : ℕ) : Chart n →ₗ[ℝ] Chart n where
  toFun x i := lap (anchored x) i.castSucc
  map_add' x y := by
    have h (i : Fin (n + 1)) : anchored (x + y) i = anchored x i + anchored y i := by
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    funext i
    simp only [lap, h, Pi.add_apply]
    ring
  map_smul' c x := by
    have h (i : Fin (n + 1)) : anchored (c • x) i = c * anchored x i := by
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    funext i
    simp only [RingHom.id_apply, lap, h, Pi.smul_apply, smul_eq_mul]
    ring

theorem complete_slopeMap {n : ℕ} (x : Chart n) :
    complete (slopeMap n x) = lap (anchored x) :=
  complete_restrict _ (sum_lap _)

theorem lap_eq_zero_constant {n : ℕ} {x : Chart (n + 1)}
    (h : lap x = 0) : ∀ i j, x i = x j := by
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  have step (i) (hi : x i = x k) : x (next n i) = x k := by
    have hi' := congrFun h i
    change 2 * x i - x (next n i) - x ((next n).symm i) = 0 at hi'
    linarith [hk (next n i) (Finset.mem_univ _), hk ((next n).symm i) (Finset.mem_univ _)]
  have iter (a : ℕ) : x ((next n)^[a] k) = x k := by
    induction a with
    | zero => rfl
    | succ a ih =>
      rw [Function.iterate_succ_apply']
      exact step _ ih
  have all (i : Fin (n + 1)) : x i = x k := by
    have he : finCycle (i - k) k = i := by simp [add_comm k, sub_add_cancel]
    rw [finCycle_eq_finRotate_iterate] at he
    rw [← he]
    exact iter _
  intro i j
  rw [all i, all j]

theorem slopeMap_injective (n : ℕ) : Function.Injective (slopeMap n) := by
  apply (LinearMap.ker_eq_bot).mp
  rw [Submodule.eq_bot_iff]
  intro x hx
  have h : lap (anchored x) = 0 := by
    rw [← complete_slopeMap, LinearMap.mem_ker.mp hx]
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  funext i
  simpa using lap_eq_zero_constant h i.castSucc (Fin.last n)

noncomputable def heightEquiv (n : ℕ) : Chart n ≃ₗ[ℝ] Chart n :=
  (LinearEquiv.ofInjectiveEndo (slopeMap n) (slopeMap_injective n)).symm

theorem lap_height {n : ℕ} (u : Chart n) :
    lap (anchored (heightEquiv n u)) = complete u := by
  rw [← complete_slopeMap]
  exact congrArg complete ((heightEquiv n).symm_apply_apply u)

end BorelRenewal
