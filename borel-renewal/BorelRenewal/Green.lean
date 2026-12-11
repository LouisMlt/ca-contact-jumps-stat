module

public import BorelRenewal.Simplex
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Dirichlet Green coordinates for the manuscript's polytope.
The `Fin n` coordinates are manuscript indices 1 through n, for m = n+1. -/

open scoped BigOperators ENNReal
open Set MeasureTheory

@[expose] public section

namespace BorelRenewal

noncomputable def green (m t h : ℕ) : ℝ :=
  (min t h : ℝ) * ((m : ℝ) - (max t h : ℝ)) / m

theorem green_eq_hinge {m : ℕ} (hm : 0 < m) (t h : ℕ) :
    green m t h = (t : ℝ) * ((m : ℝ) - h) / m - max ((t : ℝ) - h) 0 := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  rcases le_total t h with hle | hle
  · have hle' : (t : ℝ) ≤ h := by exact_mod_cast hle
    simp [green, min_eq_left hle', max_eq_right hle', max_eq_right (sub_nonpos.mpr hle')]
  · have hle' : (h : ℝ) ≤ t := by exact_mod_cast hle
    rw [green, min_eq_right hle', max_eq_left hle', max_eq_left (sub_nonneg.mpr hle')]
    field_simp
    ring

private theorem hinge_diff (t h : ℕ) :
    2 * max (((t + 1 : ℕ) : ℝ) - h) 0 - max ((t : ℝ) - h) 0 -
      max (((t + 2 : ℕ) : ℝ) - h) 0 = if t + 1 = h then -1 else 0 := by
  by_cases he : t + 1 = h
  · subst h
    norm_num [Nat.cast_add]
  · rw [ite_eq_right he]
    rcases (show h ≤ t ∨ t + 2 ≤ h by omega) with hl | hr
    · have h0 : (h : ℝ) ≤ t := by exact_mod_cast hl
      have h1 : (h : ℝ) ≤ (t + 1 : ℕ) := by exact_mod_cast (show h ≤ t + 1 by omega)
      have h2 : (h : ℝ) ≤ (t + 2 : ℕ) := by exact_mod_cast (show h ≤ t + 2 by omega)
      rw [max_eq_left (sub_nonneg.mpr h0), max_eq_left (sub_nonneg.mpr h1),
        max_eq_left (sub_nonneg.mpr h2)]
      push_cast
      ring
    · have h0 : (t : ℝ) ≤ h := by exact_mod_cast (show t ≤ h by omega)
      have h1 : ((t + 1 : ℕ) : ℝ) ≤ h := by exact_mod_cast (show t + 1 ≤ h by omega)
      have h2 : ((t + 2 : ℕ) : ℝ) ≤ h := by exact_mod_cast hr
      rw [max_eq_right (sub_nonpos.mpr h0), max_eq_right (sub_nonpos.mpr h1),
        max_eq_right (sub_nonpos.mpr h2)]
      ring

theorem green_diff {m : ℕ} (hm : 0 < m) (t h : ℕ) :
    2 * green m (t + 1) h - green m t h - green m (t + 2) h =
      if t + 1 = h then 1 else 0 := by
  simp only [green_eq_hinge hm]
  have hd := hinge_diff t h
  have hlin : 2 * ((↑(t + 1) : ℝ) * (↑m - ↑h) / ↑m) -
      (↑t : ℝ) * (↑m - ↑h) / ↑m - (↑(t + 2) : ℝ) * (↑m - ↑h) / ↑m = 0 := by
    push_cast
    ring
  split_ifs at hd ⊢ <;> linarith

noncomputable def chordResidual {n : ℕ} (δ : ℝ) (u : Chart n) (t : ℕ) : ℝ :=
  (∑ h : Fin n, green (n + 1) t (h.val + 1) * u h) -
    δ / 2 * (t : ℝ) * ((n + 1 : ℕ) - (t : ℝ))

@[simp] theorem chordResidual_zero {n : ℕ} (δ : ℝ) (u : Chart n) :
    chordResidual δ u 0 = 0 := by
  have hz (h : Fin n) : (0 : ℝ) ≤ (h.val : ℝ) + 1 := by positivity
  simp [chordResidual, green, min_eq_left (hz _)]

@[simp] theorem chordResidual_end {n : ℕ} (δ : ℝ) (u : Chart n) :
    chordResidual δ u (n + 1) = 0 := by
  simp [chordResidual, green]

theorem chordResidual_diff {n : ℕ} (δ : ℝ) (u : Chart n) (i : Fin n) :
    2 * chordResidual δ u (i.val + 1) - chordResidual δ u i.val -
      chordResidual δ u (i.val + 2) = u i - δ := by
  have hsum :
      (∑ j : Fin n, (2 * green (n + 1) (i.val + 1) (j.val + 1) -
        green (n + 1) i.val (j.val + 1) - green (n + 1) (i.val + 2) (j.val + 1)) * u j) = u i := by
    classical
    rw [Finset.sum_eq_single i]
    · simp [green_diff (Nat.succ_pos n)]
    · intro j _ hji
      have he : i.val + 1 ≠ j.val + 1 := by
        intro he
        exact hji (Fin.ext (by omega))
      rw [green_diff (Nat.succ_pos n), ite_eq_right he, zero_mul]
    · simp
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc] at hsum
  unfold chordResidual
  rw [mul_sub, Finset.mul_sum]
  push_cast
  linarith only [hsum, show
    2 * (δ / 2 * ((i.val : ℝ) + 1) * ((n : ℝ) + 1 - ((i.val : ℝ) + 1))) -
      δ / 2 * (i.val : ℝ) * ((n : ℝ) + 1 - i.val) -
      δ / 2 * ((i.val : ℝ) + 2) * ((n : ℝ) + 1 - ((i.val : ℝ) + 2)) = δ by ring]

theorem lap_anchored_of_path {n : ℕ} (f : ℕ → ℝ) (hf0 : f 0 = 0) (hfn : f (n + 1) = 0)
    (i : Fin n) :
    lap (anchored (fun j : Fin n => f (j.val + 1))) i.castSucc =
      2 * f (i.val + 1) - f i.val - f (i.val + 2) := by
  have hanchor (j : Fin (n + 1)) :
      anchored (fun j : Fin n => f (j.val + 1)) j = f (j.val + 1) := by
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa using hfn.symm
    · simp
  have hn : (next n i.castSucc).val = i.val + 1 :=
    coe_finRotate_of_ne_last (Fin.castSucc_ne_last i)
  have hp : anchored (fun j : Fin n => f (j.val + 1)) ((next n).symm i.castSucc) = f i.val := by
    by_cases h : i.val = 0
    · have hi : i.castSucc = (0 : Fin (n + 1)) := Fin.ext h
      have hs : (next n).symm i.castSucc = Fin.last n := by
        apply (next n).injective
        rw [(next n).apply_symm_apply, hi]
        exact (finRotate_last (n := n)).symm
      rw [hs, anchored_last, h, hf0]
    · have hi : i.castSucc ≠ (0 : Fin (n + 1)) := fun he => h (congrArg Fin.val he)
      rw [hanchor, show ((next n).symm i.castSucc).val = i.val - 1 from
        coe_finRotate_symm_of_ne_zero hi]
      congr 1
      omega
  rw [lap, hp, hanchor (next n i.castSucc), hn, anchored_castSucc]
  ring_nf

theorem chordResidual_eq_height {n : ℕ} (δ : ℝ) (u : Chart n) (i : Fin n) :
    chordResidual δ u (i.val + 1) = cycleHeight (fun j => u j - δ) i.castSucc := by
  let v : Chart n := fun j => u j - δ
  have he : (fun j : Fin n => chordResidual δ u (j.val + 1)) = heightEquiv n v := by
    apply slopeMap_injective n
    funext j
    change lap (anchored (fun j : Fin n => chordResidual δ u (j.val + 1))) j.castSucc =
      lap (anchored (heightEquiv n v)) j.castSucc
    rw [lap_anchored_of_path _ (chordResidual_zero _ _) (chordResidual_end _ _),
      lap_height, complete_castSucc, chordResidual_diff]
  rw [cycleHeight, anchored_castSucc]
  change _ = (heightEquiv n v) i
  exact congrFun he i

/-- Equation (3) in the original, noncentered increment coordinates. -/
def residualPolytope (n : ℕ) (δ : ℝ) : Set (Chart n) :=
  {u | (∀ i, 0 ≤ u i) ∧ ∀ t : Fin n, chordResidual δ u (t.val + 1) ≤ 0}

theorem mem_residualPolytope_iff_green {n : ℕ} (δ : ℝ) (u : Chart n) :
    u ∈ residualPolytope n δ ↔
      (∀ i, 0 ≤ u i) ∧ ∀ t : Fin n,
    (∑ h : Fin n, green (n + 1) (t.val + 1) (h.val + 1) * u h) ≤
      δ / 2 * ((t.val + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) - ((t.val + 1 : ℕ) : ℝ)) := by
  simp only [residualPolytope, Set.mem_ofPred_eq, chordResidual, sub_nonpos]

theorem residualPolytope_eq_preimage (n : ℕ) (δ : ℝ) (hδ : 0 ≤ δ) :
    residualPolytope n δ = (fun u : Chart n => u + fun _ => -δ) ⁻¹'
      heightSector δ (Fin.last n) := by
  ext u
  let v : Chart n := fun j => u j - δ
  have hv : (u + fun _ => -δ) = v := by
    funext j
    simp [v, sub_eq_add_neg]
  simp only [Set.mem_preimage, hv]
  have hres (i : Fin n) : chordResidual δ u (i.val + 1) = cycleHeight v i.castSucc :=
    chordResidual_eq_height δ u i
  have hlast : cycleHeight v (Fin.last n) = 0 := anchored_last _
  change ((∀ i, 0 ≤ u i) ∧ ∀ i : Fin n, chordResidual δ u (i.val + 1) ≤ 0) ↔
    (∀ i, -δ ≤ complete v i) ∧ ∀ i, cycleHeight v i ≤ cycleHeight v (Fin.last n)
  simp only [hlast]
  constructor
  · rintro ⟨hu, hr⟩
    have hcycle : ∀ i, cycleHeight v i ≤ 0 := fun i =>
      Fin.lastCases hlast.le (fun j => hres j ▸ hr j) i
    refine ⟨fun i => Fin.lastCases ?_ (fun j => ?_) i, hcycle⟩
    · rw [← lap_height, ← show cycleHeight v = anchored (heightEquiv n v) from rfl, lap, hlast]
      linarith [hcycle (next n (Fin.last n)), hcycle ((next n).symm (Fin.last n))]
    · rw [complete_castSucc]
      change -δ ≤ u j - δ
      linarith [hu j]
  · rintro ⟨hu, hr⟩
    refine ⟨fun i => ?_, fun i => by rw [hres]; exact hr i.castSucc⟩
    have h := hu i.castSucc
    rw [complete_castSucc] at h
    change -δ ≤ u i - δ at h
    linarith

theorem volume_residualPolytope (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    volume (residualPolytope n δ) =
      ENNReal.ofReal (((n + 1 : ℕ) * δ) ^ n / (n + 1).factorial) := by
  rw [residualPolytope_eq_preimage n δ hδ, measure_preimage_add_right]
  have h := volume_centeredSimplex_eq_mul_sector n δ
  rw [volume_centeredSimplex n hδ] at h
  have hn : (↑(n + 1) : ℝ≥0∞) ≠ 0 := by positivity
  calc
    volume (heightSector δ (Fin.last n)) =
        ENNReal.ofReal (((n + 1 : ℕ) * δ) ^ n / n.factorial) / (n + 1 : ℕ) := by
      rw [h, mul_comm, ENNReal.mul_div_cancel_right hn (ENNReal.natCast_ne_top _)]
    _ = _ := by
      rw [← ENNReal.ofReal_natCast (n + 1), ← ENNReal.ofReal_div_of_pos (by positivity)]
      congr 1
      push_cast [Nat.factorial_succ]
      field_simp [show (n.factorial : ℝ) ≠ 0 by positivity]


/-- Equation (8) in the manuscript's form, with dimension `m - 1`. -/
theorem volume_residualPolytope_cayley (m : ℕ) (hm : 2 ≤ m) {δ : ℝ} (hδ : 0 ≤ δ) :
    MeasureTheory.volume.real (residualPolytope (m - 1) δ) =
      (m : ℝ) ^ (m - 2) / ((m - 1).factorial : ℝ) * δ ^ (m - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
  have h1 : n + 2 - 1 = n + 1 := by omega
  have h2 : n + 2 - 2 = n := by omega
  rw [h1, h2, measureReal_def, volume_residualPolytope (n + 1) hδ,
    ENNReal.toReal_ofReal (by positivity), mul_pow, pow_succ ((n + 2 : ℕ) : ℝ) n,
    Nat.factorial_succ (n + 1), Nat.cast_mul]
  field_simp [show ((n + 2 : ℕ) : ℝ) ≠ 0 by positivity,
    show ((n + 1).factorial : ℝ) ≠ 0 by positivity]

end BorelRenewal
