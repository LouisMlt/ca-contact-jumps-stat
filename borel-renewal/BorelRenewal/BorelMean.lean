module

public import BorelRenewal.Palm
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Set Filter
open scoped BigOperators ENNReal Topology

@[expose] public section

namespace BorelRenewal

noncomputable def borelReal (δ : ℝ) (n : ℕ) : ℝ := (borelMass δ n).toReal

theorem borelReal_nonneg (δ : ℝ) (n : ℕ) : 0 ≤ borelReal δ n := ENNReal.toReal_nonneg

private noncomputable def tilt (t : ℝ) : ℝ := t * Real.exp (-t)

private theorem tilt_pos {t : ℝ} (ht : 0 < t) : 0 < tilt t :=
  mul_pos ht (Real.exp_pos _)

private theorem tilt_deriv (t : ℝ) :
    HasDerivAt tilt (Real.exp (-t) * (1 - t)) t := by
  have hex : HasDerivAt (fun s : ℝ => Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
    (hasDerivAt_id t).neg.exp
  have h := (hasDerivAt_id t).mul hex
  change HasDerivAt (id * fun s : ℝ => Real.exp (-s)) _ t
  convert h using 1
  simp only [id_eq]
  ring

private theorem tilt_strictMono : StrictMonoOn tilt (Ioo 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · exact (fun t _ => (tilt_deriv t).continuousAt.continuousWithinAt)
  · rw [isOpen_Ioo.interior_eq]
    intro t ht
    rw [(tilt_deriv t).deriv]
    exact mul_pos (Real.exp_pos _) (sub_pos.mpr ht.2)

private theorem borelReal_tilt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (n : ℕ) :
    borelReal a n * (tilt b / tilt a) ^ (n + 1) = (b / a) * borelReal b n := by
  have hform (t : ℝ) (ht : 0 < t) :
      borelReal t n =
        (tilt t ^ (n + 1) / t) * (((n + 1 : ℕ) : ℝ) ^ n / (n + 1).factorial) := by
    unfold borelReal borelMass
    rw [ENNReal.toReal_ofReal (by positivity), mul_pow]
    unfold tilt
    rw [mul_pow, ← Real.exp_nat_mul, pow_succ t n]
    have he : ((n + 1 : ℕ) : ℝ) * (-t) = -t * ((n + 1 : ℕ) : ℝ) := by ring
    rw [he, mul_comm (t ^ n) t, mul_assoc t, mul_div_cancel_left₀ _ ht.ne']
    rw [mul_div_assoc]
    ring
  rw [hform a ha, hform b hb, div_pow]
  have hne : tilt a ≠ 0 := (tilt_pos ha).ne'
  field_simp [ha.ne', hb.ne', hne]

theorem borelReal_summable {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) :
    Summable (borelReal δ) :=
  ENNReal.summable_toReal (by rw [borelMass_normalized hδ hδ']; simp)

theorem borelReal_normalized {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) :
    ∑' n, borelReal δ n = 1 := by
  change (∑' n, (borelMass δ n).toReal) = 1
  rw [← ENNReal.tsum_toReal_eq (f := borelMass δ) (fun _ => ENNReal.ofReal_ne_top),
    borelMass_normalized hδ hδ', ENNReal.toReal_one]

private theorem borelReal_le_one {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) (n : ℕ) :
    borelReal δ n ≤ 1 := by
  have h := (borelReal_summable hδ hδ').le_tsum n (fun i _ => borelReal_nonneg δ i)
  rw [borelReal_normalized hδ hδ'] at h
  exact h

private theorem borelReal_pgf_deriv {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    Summable (fun n => borelReal δ n * ((n + 1 : ℕ) : ℝ)) ∧
    HasDerivAt (fun z : ℝ => ∑' n, borelReal δ n * z ^ (n + 1))
      (∑' n, borelReal δ n * ((n + 1 : ℕ) : ℝ)) 1 := by
  let t := (δ + 1) / 2
  have ht : δ < t := by dsimp [t]; linarith
  have ht' : t < 1 := by dsimp [t]; linarith
  let R := tilt t / tilt δ
  have hR : 1 < R := (lt_div_iff₀ (tilt_pos hδ)).2 (by
    rw [one_mul]
    exact tilt_strictMono ⟨hδ, hδ'⟩ ⟨hδ.trans ht, ht'⟩ ht)
  have hR0 : 0 < R := by linarith
  let r := (R + 1) / 2
  have hr : 1 < r := by dsimp [r]; linarith
  have hr' : r < R := by dsimp [r]; linarith
  have hr0 : 0 < r := by linarith
  let C := t / δ / R
  have hC : 0 ≤ C := div_nonneg (div_nonneg (hδ.trans ht).le hδ.le) hR0.le
  let u (n : ℕ) := C * (((n + 1 : ℕ) : ℝ) * (r / R) ^ n)
  have hratio : ‖r / R‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr0.le hR0.le)]
    exact (div_lt_one hR0).2 hr'
  have hu : Summable u := by
    apply Summable.mul_left
    simpa only [Nat.cast_succ, add_mul, one_mul, pow_one] using
      (summable_pow_mul_geometric_of_norm_lt_one 1 hratio).add
        (summable_geometric_of_norm_lt_one hratio)
  have hb (n : ℕ) : borelReal δ n * R ^ n ≤ C := by
    have he : borelReal δ n * R ^ (n + 1) = (t / δ) * borelReal t n :=
      borelReal_tilt hδ (hδ.trans ht) n
    have hh := mul_le_mul_of_nonneg_left (borelReal_le_one (hδ.trans ht).le ht' n)
      (div_nonneg (hδ.trans ht).le hδ.le)
    rw [← he, mul_one, pow_succ, ← mul_assoc] at hh
    exact (le_div_iff₀ hR0).2 hh
  let g (n : ℕ) (z : ℝ) := borelReal δ n * z ^ (n + 1)
  let d (n : ℕ) (z : ℝ) := borelReal δ n * ((n + 1 : ℕ) : ℝ) * z ^ n
  have hd (n : ℕ) (z : ℝ) : HasDerivAt (g n) (d n z) z := by
    have h := ((hasDerivAt_id z).pow (n + 1)).const_mul (borelReal δ n)
    simpa [g, d, mul_assoc, id] using h
  have hbd (n : ℕ) (z : ℝ) (hz : z ∈ Ioo (-r) r) : ‖d n z‖ ≤ u n := by
    have hzn : |z| ≤ r := abs_le.2 ⟨hz.1.le, hz.2.le⟩
    have hrpow : 0 ≤ (r / R) ^ n := pow_nonneg (div_nonneg hr0.le hR0.le) _
    have he : borelReal δ n * r ^ n =
        (borelReal δ n * R ^ n) * (r / R) ^ n := by
      have he' : R * (r / R) = r := by field_simp [hR0.ne']
      rw [mul_assoc, ← mul_pow, he']
    calc
      ‖d n z‖ = ((n + 1 : ℕ) : ℝ) * (borelReal δ n * |z| ^ n) := by
        simp only [d, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (borelReal_nonneg δ n),
          abs_of_nonneg (show (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) from Nat.cast_nonneg _)]
        ring
      _ ≤ ((n + 1 : ℕ) : ℝ) * (borelReal δ n * r ^ n) := by
        gcongr
        exact borelReal_nonneg δ n
      _ ≤ u n := by
        rw [he]
        unfold u
        calc
          _ ≤ ((n + 1 : ℕ) : ℝ) * (C * (r / R) ^ n) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb n) hrpow) (by positivity)
          _ = _ := by ring
  have hnear : (1 : ℝ) ∈ Ioo (-r) r := ⟨by linarith, hr⟩
  have hsum : Summable (fun n => g n 1) := by
    simpa [g] using borelReal_summable hδ.le hδ'
  have hder := hasDerivAt_tsum_of_isPreconnected (g := g) (g' := d) hu isOpen_Ioo
    (convex_Ioo _ _).isPreconnected (fun n z _ => hd n z) hbd hnear hsum hnear
  have hsd : Summable (fun n => d n 1) := Summable.of_norm_bounded hu (fun n => hbd n 1 hnear)
  simpa only [g, d, one_pow, mul_one] using And.intro hsd hder

theorem borelReal_mean {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∑' n, borelReal δ n * ((n + 1 : ℕ) : ℝ) = 1 / (1 - δ) := by
  let P (z : ℝ) := ∑' n, borelReal δ n * z ^ (n + 1)
  let M : ℝ := ∑' n, borelReal δ n * ((n + 1 : ℕ) : ℝ)
  have hp : HasDerivAt P M (tilt δ / tilt δ) := by
    rw [div_self (tilt_pos hδ).ne']
    exact (borelReal_pgf_deriv hδ hδ').2
  have ht : HasDerivAt (fun t => tilt t / tilt δ) ((1 - δ) / δ) δ := by
    convert (tilt_deriv δ).div_const (tilt δ) using 1
    unfold tilt
    field_simp [hδ.ne', (Real.exp_pos (-δ)).ne']
  have heq : (fun t : ℝ => t / δ) =ᶠ[𝓝 δ] (P ∘ fun t => tilt t / tilt δ) := by
    filter_upwards [Ioo_mem_nhds hδ hδ'] with t ht'
    change t / δ = P (tilt t / tilt δ)
    unfold P
    simp_rw [borelReal_tilt hδ ht'.1]
    rw [(borelReal_summable ht'.1.le ht'.2).tsum_mul_left, borelReal_normalized ht'.1.le ht'.2, mul_one]
  have h := (hp.comp δ ht).congr_of_eventuallyEq heq
  have hd : HasDerivAt (fun t : ℝ => t / δ) (1 / δ) δ := (hasDerivAt_id δ).div_const δ
  have he : M * ((1 - δ) / δ) = 1 / δ := h.unique hd
  change M = _
  apply (eq_div_iff (sub_ne_zero.mpr (ne_of_gt hδ'))).2
  field_simp [hδ.ne'] at he
  exact he

theorem borelMass_mean {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∑' n, (n + 1 : ℕ) * borelMass δ n = ENNReal.ofReal (1 / (1 - δ)) := by
  rw [← borelReal_mean hδ hδ',
    ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (borelReal_nonneg _ _) (Nat.cast_nonneg _))
      (borelReal_pgf_deriv hδ hδ').1]
  apply tsum_congr
  intro n
  rw [ENNReal.ofReal_mul (borelReal_nonneg _ _), ← ENNReal.ofReal_natCast, mul_comm]
  unfold borelReal
  have hf : borelMass δ n ≠ ∞ := ENNReal.ofReal_ne_top
  rw [ENNReal.ofReal_toReal hf]

end BorelRenewal
