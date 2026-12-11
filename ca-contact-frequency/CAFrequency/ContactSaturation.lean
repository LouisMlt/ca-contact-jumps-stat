module

public import CAFrequency.Counting
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter
open scoped BigOperators Topology

namespace CAFrequency

noncomputable section

def prefixMean (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, f i

theorem prefixMean_mono {f g : ℕ → ℝ} (h : ∀ i, f i ≤ g i) (N : ℕ) :
    prefixMean f N ≤ prefixMean g N :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i) (by positivity)

theorem prefixMean_sub (f g : ℕ → ℝ) (N : ℕ) :
    prefixMean (fun i => f i - g i) N = prefixMean f N - prefixMean g N := by
  simp only [prefixMean, Finset.sum_sub_distrib, mul_sub]

theorem prefixMean_add (f g : ℕ → ℝ) (N : ℕ) :
    prefixMean (fun i => f i + g i) N = prefixMean f N + prefixMean g N := by
  simp only [prefixMean, Finset.sum_add_distrib, mul_add]

theorem prefixMean_div_const (f : ℕ → ℝ) (b : ℝ) (N : ℕ) :
    prefixMean (fun i => f i / b) N = prefixMean f N / b := by
  simp only [prefixMean, div_eq_mul_inv, ← Finset.sum_mul, mul_assoc]

/-- A spurious local contact either has a small local signed margin, or
the loss of positive margin accounts for its indicator. -/
theorem contact_indicator_sub_le_of_margin {p : ℕ → Prop} {z g : ℕ → ℝ}
    {i : ℕ} {η : ℝ} (hη : 0 < η) (hflag : p i → 0 ≤ z i)
    (hdom : g i ≤ max (z i) 0) (hzero : ¬ p i → g i = 0) :
    0 ≤ indicator (fun j => 0 ≤ z j) i - indicator p i ∧
    indicator (fun j => 0 ≤ z j) i - indicator p i ≤
      indicator (fun j => 0 ≤ z j ∧ z j ≤ η) i + (max (z i) 0 - g i) / η := by
  classical
  have hnonneg : 0 ≤ (max (z i) 0 - g i) / η := div_nonneg (sub_nonneg.mpr hdom) hη.le
  by_cases hp : p i
  · simp only [indicator, hp, hflag hp, ite_true, sub_self]
    exact ⟨le_rfl, add_nonneg (by split <;> norm_num) hnonneg⟩
  · by_cases hz : 0 ≤ z i
    · by_cases hband : z i ≤ η
      · simp only [indicator, hp, hz, hband, true_and, ite_true, ite_false, sub_zero, zero_le_one,
          true_and]
        linarith
      · simp only [indicator, hp, hz, hband, true_and, ite_true, ite_false, sub_zero, zero_le_one,
          true_and, zero_add, max_eq_left hz, hzero hp]
        exact (le_div_iff₀ hη).mpr (by linarith only [lt_of_not_ge hband])
    · simp only [indicator, hp, hz, false_and, ite_false, sub_self, zero_add]
      exact ⟨le_rfl, hnonneg⟩

theorem eventual_empirical_contact_mismatch_le {p : ℕ → Prop} {z g : ℕ → ℝ}
    {η d α ε : ℝ} (hη : 0 < η) (hε : 0 < ε)
    (hflag : ∀ i, p i → 0 ≤ z i) (hdom : ∀ i, g i ≤ max (z i) 0)
    (hzero : ∀ i, ¬ p i → g i = 0)
    (hglobal : Tendsto (prefixMean g) atTop (𝓝 α))
    (hlocal : Tendsto (prefixMean (fun i => max (z i) 0)) atTop (𝓝 d))
    (hband : ∀ e : ℝ, 0 < e → ∀ᶠ N in atTop,
      prefixMean (indicator (fun i => 0 ≤ z i ∧ z i ≤ η)) N ≤ η + e) :
    ∀ᶠ N in atTop, prefixMean (indicator (fun i => 0 ≤ z i)) N - prefixMean (indicator p) N ≤
      η + (d - α) / η + ε := by
  have htail := ((hlocal.sub hglobal).div_const η).eventually
    (Iio_mem_nhds (show (d - α) / η < (d - α) / η + ε / 2 by linarith))
  filter_upwards [hband (ε / 2) (by positivity), htail] with N hbandN htailN
  change (prefixMean (fun i => max (z i) 0) N - prefixMean g N) / η <
    (d - α) / η + ε / 2 at htailN
  have h := prefixMean_mono (fun i =>
    (contact_indicator_sub_le_of_margin hη (hflag i) (hdom i) (hzero i)).2) N
  rw [prefixMean_sub, prefixMean_add, prefixMean_div_const, prefixMean_sub] at h
  linarith only [h, hbandN, htailN]

/-- Conservation and local saturation give the global contact density.
The radius is chosen after the target accuracy and before the sample cutoff. -/
theorem contact_density_of_conservation_saturation {p : ℕ → Prop} {z : ℕ → ℕ → ℝ}
    {g d : ℕ → ℝ} {α : ℝ} (hflag : ∀ R i, p i → 0 ≤ z R i)
    (hdom : ∀ R i, g i ≤ max (z R i) 0) (hzero : ∀ i, ¬ p i → g i = 0)
    (hglobal : Tendsto (prefixMean g) atTop (𝓝 α))
    (hlocal : ∀ R, Tendsto (prefixMean (fun i => max (z R i) 0)) atTop (𝓝 (d R)))
    (hflags : ∀ R, Tendsto (prefixMean (indicator (fun i => 0 ≤ z R i))) atTop (𝓝 (d R)))
    (hband : ∀ R η, 0 < η → ∀ e : ℝ, 0 < e → ∀ᶠ N in atTop,
      prefixMean (indicator (fun i => 0 ≤ z R i ∧ z R i ≤ η)) N ≤ η + e)
    (hd : Tendsto d atTop (𝓝 α)) :
    Tendsto (prefixMean (indicator p)) atTop (𝓝 α) := by
  refine Metric.tendsto_atTop.2 (fun ε hε => eventually_atTop.1 ?_)
  let η := ε / 8
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨R, hR⟩ := Metric.tendsto_atTop.1 hd (min (ε / 4) (η * ε / 8))
    (lt_min (by positivity) (by positivity))
  have hr := hR R (le_refl R)
  rw [Real.dist_eq, abs_lt] at hr
  have hR1 : |d R - α| < ε / 4 := (abs_lt.2 hr).trans_le (min_le_left _ _)
  have hR2 : (d R - α) / η < ε / 8 := (div_lt_iff₀ hη).mpr (by
    have h := (abs_lt.2 hr).trans_le (min_le_right _ _)
    linarith only [le_abs_self (d R - α), h, show η * ε / 8 = ε / 8 * η by ring])
  have hmis := eventual_empirical_contact_mismatch_le hη (show 0 < ε / 8 by positivity)
    (hflag R) (hdom R) hzero hglobal (hlocal R) (hband R η hη)
  have hloc := (hflags R).eventually (Metric.ball_mem_nhds (d R) (show 0 < ε / 4 by positivity))
  filter_upwards [hmis, hloc] with N hm hl
  have hle : prefixMean (indicator p) N ≤ prefixMean (indicator (fun i => 0 ≤ z R i)) N :=
    prefixMean_mono (fun i => sub_nonneg.mp
      (contact_indicator_sub_le_of_margin hη (hflag R i) (hdom R i) (hzero i)).1) N
  change dist (prefixMean (indicator (fun i => 0 ≤ z R i)) N) (d R) < ε / 4 at hl
  rw [Real.dist_eq, abs_lt] at hl ⊢
  rw [abs_lt] at hR1
  dsimp [η] at hm hR2
  constructor <;> linarith only [hm, hl.1, hl.2, hR1.1, hR1.2, hle, hR2, hε]

end

end CAFrequency
