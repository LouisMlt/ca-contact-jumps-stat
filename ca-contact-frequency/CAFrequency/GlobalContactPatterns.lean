module

public import CAFrequency.ContactSaturation
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter
open scoped BigOperators Topology

namespace CAFrequency

noncomputable section

def contactPattern (F : Finset ℕ) (bits : ℕ → Bool) (p : ℕ → Prop) (i : ℕ) : Prop :=
  ∀ j ∈ F, p (i + j) ↔ bits j = true

private theorem abs_indicator_pattern_sub_le {p q : ℕ → Prop} (hpq : ∀ i, p i → q i)
    (F : Finset ℕ) (bits : ℕ → Bool) (i : ℕ) :
    |indicator (contactPattern F bits q) i - indicator (contactPattern F bits p) i| ≤
      ∑ j ∈ F, (indicator q (i + j) - indicator p (i + j)) := by
  classical
  have hnon (j : ℕ) : 0 ≤ indicator q (i + j) - indicator p (i + j) := by
    by_cases h : p (i + j)
    · simp [indicator, h, hpq _ h]
    · simpa only [indicator, h, ite_false, sub_zero] using indicator_nonneg q (i + j)
  by_cases h : ∀ j ∈ F, p (i + j) ↔ q (i + j)
  · have he : contactPattern F bits q i ↔ contactPattern F bits p i := by
      unfold contactPattern
      exact forall_congr' fun j => forall_congr' fun hj => by rw [h j hj]
    simp only [indicator, he, sub_self, abs_zero]
    exact Finset.sum_nonneg fun j _ => hnon j
  · push Not at h
    obtain ⟨j, hj, hj'⟩ := h
    obtain ⟨hp, hq⟩ := hj'.resolve_left fun h => h.2 (hpq _ h.1)
    have hone : indicator q (i + j) - indicator p (i + j) = 1 := by simp [indicator, hp, hq]
    have hle := Finset.single_le_sum (f := fun j => indicator q (i + j) - indicator p (i + j))
      (fun j _ => hnon j) hj
    rw [hone] at hle
    apply le_trans _ hle
    apply abs_le.mpr
    constructor <;> linarith only [indicator_nonneg (contactPattern F bits q) i,
      indicator_nonneg (contactPattern F bits p) i, indicator_le_one (contactPattern F bits q) i,
      indicator_le_one (contactPattern F bits p) i]

private theorem prefixMean_shift_le {f : ℕ → ℝ} (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1)
    (j N : ℕ) : prefixMean (fun i => f (i + j)) N ≤ prefixMean f N + (j : ℝ) / N := by
  unfold prefixMean
  have h := Finset.sum_range_add f j N
  rw [add_comm j N, Finset.sum_range_add f N j] at h
  have hl : 0 ≤ ∑ i ∈ Finset.range j, f i := Finset.sum_nonneg (fun _ _ => hf0 _)
  have hr : ∑ i ∈ Finset.range j, f (N + i) ≤ (j : ℝ) :=
    (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) (fun _ _ => hf1 _)).trans_eq (by simp)
  have hs : ∑ i ∈ Finset.range N, f (i + j) ≤ (∑ i ∈ Finset.range N, f i) + (j : ℝ) := by
    simp only [add_comm _ j] at h ⊢
    linarith only [h, hl, hr]
  have he := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (N : ℝ)⁻¹)
  rw [mul_add, mul_comm ((N : ℝ)⁻¹) (j : ℝ), ← div_eq_mul_inv] at he
  exact he

theorem prefix_pattern_error_le {p q : ℕ → Prop} (hpq : ∀ i, p i → q i)
    (F : Finset ℕ) (bits : ℕ → Bool) (N : ℕ) :
    |prefixMean (indicator (contactPattern F bits q)) N -
      prefixMean (indicator (contactPattern F bits p)) N| ≤
        (F.card : ℝ) * (prefixMean (indicator q) N - prefixMean (indicator p) N) +
          (∑ j ∈ F, (j : ℝ)) / N := by
  let m (i : ℕ) := indicator q i - indicator p i
  have hm0 (i : ℕ) : 0 ≤ m i := by
    classical
    by_cases hi : p i
    · simp [m, indicator, hi, hpq i hi]
    · simpa only [m, indicator, hi, ite_false, sub_zero] using indicator_nonneg q i
  have hm1 (i : ℕ) : m i ≤ 1 := by dsimp [m]; linarith only [indicator_le_one q i, indicator_nonneg p i]
  calc
    _ ≤ prefixMean (fun i => |indicator (contactPattern F bits q) i -
        indicator (contactPattern F bits p) i|) N := by
      rw [← prefixMean_sub]
      simp only [prefixMean, abs_mul, abs_of_nonneg (show 0 ≤ (N : ℝ)⁻¹ by positivity)]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ prefixMean (fun i => ∑ j ∈ F, m (i + j)) N :=
      prefixMean_mono (abs_indicator_pattern_sub_le hpq F bits) N
    _ = ∑ j ∈ F, prefixMean (fun i => m (i + j)) N := by
      unfold prefixMean
      rw [Finset.sum_comm, Finset.mul_sum]
    _ ≤ ∑ j ∈ F, (prefixMean m N + (j : ℝ) / N) :=
      Finset.sum_le_sum fun j _ => prefixMean_shift_le hm0 hm1 j N
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div, prefixMean_sub]

/-- Saturation transfers finite words of contact and noncontact indicators.
Only fixed-radius local statistics are needed for each word. -/
theorem contact_pattern_of_conservation_saturation {p : ℕ → Prop} {z : ℕ → ℕ → ℝ}
    {g d b : ℕ → ℝ} {α β : ℝ} (F : Finset ℕ) (bits : ℕ → Bool)
    (hflag : ∀ R i, p i → 0 ≤ z R i) (hdom : ∀ R i, g i ≤ max (z R i) 0)
    (hzero : ∀ i, ¬ p i → g i = 0) (hglobal : Tendsto (prefixMean g) atTop (𝓝 α))
    (hlocal : ∀ R, Tendsto (prefixMean (fun i => max (z R i) 0)) atTop (𝓝 (d R)))
    (hband : ∀ R η, 0 < η → ∀ e : ℝ, 0 < e → ∀ᶠ N in atTop,
      prefixMean (indicator (fun i => 0 ≤ z R i ∧ z R i ≤ η)) N ≤ η + e)
    (hd : Tendsto d atTop (𝓝 α))
    (hpattern : ∀ R, Tendsto (prefixMean (indicator (contactPattern F bits (fun i => 0 ≤ z R i))))
      atTop (𝓝 (b R))) (hb : Tendsto b atTop (𝓝 β)) :
    Tendsto (prefixMean (indicator (contactPattern F bits p))) atTop (𝓝 β) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  let C := (F.card : ℝ) + 1
  let η := ε / (16 * C)
  have hC : 0 < C := by dsimp [C]; positivity
  have hη : 0 < η := div_pos hε (by positivity)
  have hηC : C * η = ε / 16 := by dsimp [η]; field_simp [hC.ne']
  have hbound : 0 < η * η := by positivity
  have hε4 : 0 < ε / 4 := by positivity
  obtain ⟨R, hR, hRb⟩ := ((hd.eventually (Iio_mem_nhds (show α < α + η * η by linarith))).and
    (hb.eventually (Metric.ball_mem_nhds β hε4))).exists
  have hR' : (d R - α) / η < η := (div_lt_iff₀ hη).mpr (by linarith only [hR])
  have hmismatch := eventual_empirical_contact_mismatch_le hη hη (hflag R) (hdom R) hzero
    hglobal (hlocal R) (hband R η hη)
  have hl := (hpattern R).eventually (Metric.ball_mem_nhds (b R) hε4)
  have hsmall := (tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ)) (a := ∑ j ∈ F, (j : ℝ))).eventually (Iio_mem_nhds hε4)
  rw [← eventually_atTop]
  filter_upwards [hmismatch, hl, hsmall] with N hN hloc hsmallN
  have herr := prefix_pattern_error_le (hflag R) F bits N
  have herr' : |prefixMean (indicator (contactPattern F bits (fun i => 0 ≤ z R i))) N -
      prefixMean (indicator (contactPattern F bits p)) N| < ε / 2 := by
    have h := mul_le_mul_of_nonneg_left hN (Nat.cast_nonneg F.card)
    have hF : (F.card : ℝ) * η ≤ ε / 16 :=
      (mul_le_mul_of_nonneg_right (show (F.card : ℝ) ≤ C by dsimp [C]; linarith) hη.le).trans_eq hηC
    have hF' := mul_le_mul_of_nonneg_left hR'.le (Nat.cast_nonneg F.card (α := ℝ))
    simp only [mul_add] at h
    linarith only [herr, h, hF', hF, hsmallN, hε]
  change dist (prefixMean (indicator (contactPattern F bits (fun i => 0 ≤ z R i))) N) (b R) < ε / 4 at hloc
  change dist (b R) β < ε / 4 at hRb
  have ht := dist_triangle (prefixMean (indicator (contactPattern F bits p)) N)
    (prefixMean (indicator (contactPattern F bits (fun i => 0 ≤ z R i))) N) β
  have ht' := dist_triangle (prefixMean (indicator (contactPattern F bits (fun i => 0 ≤ z R i))) N) (b R) β
  have he : dist (prefixMean (indicator (contactPattern F bits p)) N)
      (prefixMean (indicator (contactPattern F bits (fun i => 0 ≤ z R i))) N) < ε / 2 := by
    rwa [dist_comm, Real.dist_eq]
  linarith only [ht, ht', he, hloc, hRb]

end

end CAFrequency
