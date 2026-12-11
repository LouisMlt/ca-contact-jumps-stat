module

public import BorelRenewal.Cycle
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

/-! Cut the centered simplex into equal-volume sectors according to the
location of the maximum of the integrated cyclic path. -/

open scoped BigOperators
open Set MeasureTheory

@[expose] public section

namespace BorelRenewal

def permute {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) : Chart n →ₗ[ℝ] Chart n where
  toFun u i := complete u (p i.castSucc)
  map_add' u v := by
    have h (i : Fin (n + 1)) : complete (u + v) i = complete u i + complete v i := by
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Finset.sum_add_distrib, add_comm]
    funext i
    exact h _
  map_smul' c u := by
    have h (i : Fin (n + 1)) : complete (c • u) i = c * complete u i := by
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [Finset.mul_sum]
    funext i
    exact h _

theorem complete_permute {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) (u : Chart n) :
    complete (permute p u) = complete u ∘ p :=
  complete_restrict _ (Equiv.sum_comp p (complete u) ▸ sum_complete u)

theorem det_permute_abs {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) :
    |LinearMap.det (permute p)| = 1 := by
  have hp (k : ℕ) : LinearMap.det (permute (p ^ k)) = LinearMap.det (permute p) ^ k := by
    induction k with
    | zero =>
      have h : permute (1 : Equiv.Perm (Fin (n + 1))) = 1 := by
        apply LinearMap.ext
        intro u
        funext i
        exact complete_castSucc u i
      simp [h]
    | succ k ih =>
      have h : permute (p ^ k.succ) = permute p * permute (p ^ k) := by
        apply LinearMap.ext
        intro u
        funext i
        change complete u ((p ^ k.succ) i.castSucc) =
          complete (permute (p ^ k) u) (p i.castSucc)
        rw [complete_permute, pow_succ]
        rfl
      rw [h, map_mul, ih, pow_succ, mul_comm]
  have h1 : permute (1 : Equiv.Perm (Fin (n + 1))) = 1 := by
    apply LinearMap.ext
    intro u
    funext i
    exact complete_castSucc u i
  have h := hp (orderOf p)
  rw [pow_orderOf_eq_one, h1, map_one] at h
  exact (abs_pow_eq_one _ (orderOf_pos p).ne').mp (by rw [← h, abs_one])

theorem volume_permute_image {n : ℕ} (p : Equiv.Perm (Fin (n + 1))) (s : Set (Chart n)) :
    volume (permute p '' s) = volume s := by
  rw [Measure.addHaar_image_linearMap, det_permute_abs, ENNReal.ofReal_one, one_mul]

def centeredSimplex (n : ℕ) (δ : ℝ) : Set (Chart n) :=
  {u | ∀ i, -δ ≤ complete u i}

noncomputable def cycleHeight {n : ℕ} (u : Chart n) : Chart (n + 1) :=
  anchored (heightEquiv n u)

def heightSector {n : ℕ} (δ : ℝ) (i : Fin (n + 1)) : Set (Chart n) :=
  {u ∈ centeredSimplex n δ | ∀ j, cycleHeight u j ≤ cycleHeight u i}

theorem cycleHeight_permute {n : ℕ} (k : Fin (n + 1)) (u : Chart n) :
    cycleHeight (permute (finCycle k) u) =
      fun i => cycleHeight u (finCycle k i) - cycleHeight u (finCycle k (Fin.last n)) := by
  let y : Chart (n + 1) :=
    fun i => cycleHeight u (finCycle k i) - cycleHeight u (finCycle k (Fin.last n))
  have hy : anchored (fun i : Fin n => y i.castSucc) = y := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [y]
  have hcomm (i : Fin (n + 1)) : next n (finCycle k i) = finCycle k (next n i) := by
    simp [next, add_right_comm]
  have hcomm' (i : Fin (n + 1)) :
      (next n).symm (finCycle k i) = finCycle k ((next n).symm i) := by
    apply (next n).injective
    rw [(next n).apply_symm_apply, hcomm, (next n).apply_symm_apply]
  have hlap : lap y = complete (permute (finCycle k) u) := by
    funext i
    rw [complete_permute]
    change lap y i = complete u (finCycle k i)
    rw [← lap_height u]
    unfold lap
    rw [hcomm, hcomm']
    change 2 * y i - y (next n i) - y ((next n).symm i) =
      2 * cycleHeight u (finCycle k i) - cycleHeight u (finCycle k (next n i)) -
        cycleHeight u (finCycle k ((next n).symm i))
    dsimp [y]
    ring
  have he : heightEquiv n (permute (finCycle k) u) = fun i : Fin n => y i.castSucc := by
    apply (slopeMap_injective n)
    funext i
    change lap (cycleHeight (permute (finCycle k) u)) i.castSucc =
      lap (anchored (fun j : Fin n => y j.castSucc)) i.castSucc
    rw [hy, hlap, cycleHeight, lap_height]
  rw [cycleHeight, he, hy]

theorem sector_image {n : ℕ} (δ : ℝ) (k i : Fin (n + 1)) :
    permute (finCycle k) '' heightSector δ (finCycle k i) = heightSector δ i := by
  have h (u : Chart n) :
      permute (finCycle k) u ∈ heightSector δ i ↔ u ∈ heightSector δ (finCycle k i) := by
    simp only [heightSector, centeredSimplex, Set.mem_ofPred_eq, complete_permute,
      Function.comp_apply, cycleHeight_permute, sub_le_sub_iff_right]
    constructor
    · rintro ⟨hu, hv⟩
      exact ⟨fun j => by simpa using hu ((finCycle k).symm j),
             fun j => by simpa using hv ((finCycle k).symm j)⟩
    · rintro ⟨hu, hv⟩
      exact ⟨fun j => hu _, fun j => hv _⟩
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact (h u).2 hu
  · intro hv
    let u := permute (finCycle k).symm v
    have he : permute (finCycle k) u = v := by
      funext j
      change complete u (finCycle k j.castSucc) = v j
      rw [complete_permute, Function.comp_apply, Equiv.symm_apply_apply, complete_castSucc]
    exact ⟨u, (h u).1 (he ▸ hv), he⟩

noncomputable def evalHeight {n : ℕ} (i : Fin (n + 1)) : Chart n →ₗ[ℝ] ℝ :=
  Fin.lastCases 0 (fun j => (LinearMap.proj j).comp (heightEquiv n).toLinearMap) i

@[simp] theorem evalHeight_apply {n : ℕ} (i : Fin (n + 1)) (u : Chart n) :
    evalHeight i u = cycleHeight u i := by
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [evalHeight, cycleHeight]

theorem volume_height_tie {n : ℕ} {i j : Fin (n + 1)} (hij : i ≠ j) :
    volume {u : Chart n | cycleHeight u i = cycleHeight u j} = 0 := by
  classical
  let f := evalHeight i - evalHeight j
  have hs : {u : Chart n | cycleHeight u i = cycleHeight u j} = f.ker := by
    ext u
    simp [f, sub_eq_zero]
  rw [hs]
  apply Measure.addHaar_submodule
  intro ht
  let v : Chart (n + 1) := fun k => if k = i then 1 else 0
  let x : Chart n := fun k => v k.castSucc - v (Fin.last n)
  have hx : anchored x = fun k => v k - v (Fin.last n) := by
    funext k
    refine Fin.lastCases ?_ (fun k => ?_) k <;> simp [x]
  have hz : (heightEquiv n).symm x ∈ f.ker := ht ▸ Submodule.mem_top
  have hh : cycleHeight ((heightEquiv n).symm x) i =
      cycleHeight ((heightEquiv n).symm x) j := by
    simpa [f, sub_eq_zero] using LinearMap.mem_ker.mp hz
  simp only [cycleHeight, LinearEquiv.apply_symm_apply, hx] at hh
  simp [v, hij.symm] at hh

theorem measurableSet_centeredSimplex (n : ℕ) (δ : ℝ) :
    MeasurableSet (centeredSimplex n δ) := by
  have h (i : Fin (n + 1)) : Continuous (fun u : Chart n => complete u i) := by
    refine Fin.lastCases ?_ (fun j => ?_) i <;> simp only [complete_last, complete_castSucc]
    · fun_prop
    · fun_prop
  simp only [centeredSimplex, Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (h i).measurable

theorem measurableSet_heightSector {n : ℕ} (δ : ℝ) (i : Fin (n + 1)) :
    MeasurableSet (heightSector δ i) := by
  have h (k : Fin (n + 1)) : Measurable (fun u : Chart n => cycleHeight u k) := by
    have he : (fun u : Chart n => cycleHeight u k) = evalHeight k :=
      funext fun u => (evalHeight_apply k u).symm
    rw [he]
    exact (evalHeight k).continuous_of_finiteDimensional.measurable
  simp only [heightSector, Set.ofPred_and, Set.ofPred_forall]
  exact (measurableSet_centeredSimplex n δ).inter <|
    MeasurableSet.iInter fun j => measurableSet_le (h j) (h i)

theorem volume_centeredSimplex_eq_mul_sector (n : ℕ) (δ : ℝ) :
    volume (centeredSimplex n δ) = (n + 1 : ℕ) * volume (heightSector δ (Fin.last n)) := by
  classical
  have hcover : ⋃ i : Fin (n + 1), heightSector δ i = centeredSimplex n δ := by
    ext u
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      exact hi.1
    · intro hu
      obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (cycleHeight u)
        Finset.univ_nonempty
      exact ⟨i, hu, fun j => hi j (Finset.mem_univ _)⟩
  have hd : Pairwise (fun i j => AEDisjoint (volume : Measure (Chart n))
      (heightSector δ i) (heightSector δ j)) := by
    intro i j hij
    rw [AEDisjoint]
    apply measure_mono_null (t := {u | cycleHeight u i = cycleHeight u j}) _ (volume_height_tie hij)
    rintro u ⟨hi, hj⟩
    exact le_antisymm (hj.2 i) (hi.2 j)
  have hv (i : Fin (n + 1)) : volume (heightSector δ i) =
      volume (heightSector δ (Fin.last n)) := by
    let k := i - Fin.last n
    have he : finCycle k (Fin.last n) = i := by simp [k, add_comm (Fin.last n)]
    rw [← sector_image δ k (Fin.last n), he, volume_permute_image]
  rw [← hcover, measure_iUnion₀ hd (fun i => (measurableSet_heightSector δ i).nullMeasurableSet),
    tsum_fintype]
  simp [hv, nsmul_eq_mul]

end BorelRenewal
