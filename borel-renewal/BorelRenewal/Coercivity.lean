module

public import BorelRenewal.CylinderLaw
import Mathlib.Probability.StrongLaw
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Ring

open Set MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology

@[expose] public section

namespace BorelRenewal

theorem exp_one_nonnegative :
    ∀ᵐ x ∂expMeasure 1, (0 : ℝ) ≤ x := by
  rw [ae_iff]
  simp only [not_le]
  change expMeasure 1 (Iio 0) = 0
  rw [expMeasure_one_eq_withDensity, withDensity_apply _ measurableSet_Iio,
    lintegral_exponentialPDF_of_nonpos le_rfl]

theorem exp_one_lintegral :
    (∫⁻ x : ℝ, ENNReal.ofReal x ∂expMeasure 1) = 1 := by
  rw [lintegral_eq_lintegral_meas_lt _ exp_one_nonnegative measurable_id.aemeasurable]
  calc
    _ = ∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (Real.exp (-t)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      exact expMeasure_one_Ioi (le_of_lt ht)
    _ = 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
        (ae_of_all _ fun t => Real.exp_nonneg (-t)), integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]

theorem exp_one_integrable : Integrable (id : ℝ → ℝ) (expMeasure 1) :=
  ⟨measurable_id.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal exp_one_nonnegative).2 (by rw [exp_one_lintegral]; simp)⟩

theorem exp_one_mean : (∫ x : ℝ, x ∂expMeasure 1) = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae exp_one_nonnegative measurable_id.aestronglyMeasurable,
    exp_one_lintegral, ENNReal.toReal_one]

theorem bilateralExp_strongLaw (f : ℕ → ℤ) (hf : Function.Injective f) :
    ∀ᵐ E ∂bilateralExp,
      Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, E (f i)) / (n : ℝ)) atTop (𝓝 1) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let X (n : ℕ) (E : ExpSample) := E (f n)
  have hmeas (i : ℕ) : Measurable (X i) := measurable_pi_apply _
  have hmap (i : ℕ) : bilateralExp.map (X i) = expMeasure 1 := by
    exact Measure.infinitePi_map_eval (fun _ : ℤ => expMeasure 1) (f i)
  have hI : Integrable (X 0) bilateralExp := by
    have hp : MeasurePreserving (X 0) bilateralExp (expMeasure 1) := ⟨hmeas _, hmap _⟩
    exact hp.integrable_comp_of_integrable exp_one_integrable
  have hident (i : ℕ) : IdentDistrib (X i) (X 0) bilateralExp bilateralExp :=
    ⟨(hmeas _).aemeasurable, (hmeas _).aemeasurable, (hmap _).trans (hmap _).symm⟩
  have hind : iIndepFun X bilateralExp := by
    exact (iIndepFun_infinitePi (P := fun _ : ℤ => expMeasure 1) (X := fun _ x => x)
      (fun _ => measurable_id)).precomp hf
  have hmean : (∫ E, X 0 E ∂bilateralExp) = 1 := by
    calc
      _ = ∫ x : ℝ, x ∂bilateralExp.map (X 0) :=
        (integral_map (hmeas 0).aemeasurable measurable_id.aestronglyMeasurable).symm
      _ = 1 := by rw [hmap, exp_one_mean]
  have h := strong_law_ae_real X hI (fun _ _ hij => hind.indepFun hij) hident
  rw [hmean] at h
  exact h

theorem walkSlope_sum (δ : ℝ) (e : ℕ → ℝ) (n : ℕ) :
    walkSlope δ e n = (n : ℝ) * δ - ∑ i ∈ Finset.range n, e i := by
  induction n with
  | zero => simp [walkSlope]
  | succ n ih =>
    rw [walkSlope_succ, ih, Finset.sum_range_succ, Nat.cast_succ]
    ring

theorem walkSlope_tendsto_atBot {δ : ℝ} (hδ : δ < 1) {e : ℕ → ℝ}
    (h : Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, e i) / (n : ℝ)) atTop (𝓝 1)) :
    Tendsto (walkSlope δ e) atTop atBot := by
  let r := (δ + 1) / 2
  have hr : δ < r := by dsimp [r]; linarith
  have hr' : r < 1 := by dsimp [r]; linarith
  have hb : Tendsto (fun n : ℕ => (n : ℝ) * (δ - r)) atTop atBot :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const_of_neg (sub_neg.mpr hr)
  apply tendsto_atBot_mono' atTop _ hb
  filter_upwards [h.eventually_const_lt hr', eventually_ge_atTop 1] with n hn hn'
  have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hmul := (lt_div_iff₀ hpos).mp hn
  rw [walkSlope_sum]
  linarith only [hmul, show (n : ℝ) * (δ - r) = (n : ℝ) * δ - r * (n : ℝ) by ring]

private theorem tendsto_atBot_of_steps {f : ℕ → ℝ}
    (h : ∀ᶠ n in atTop, f (n + 1) ≤ f n - 1) :
    Tendsto f atTop atBot := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have hlinear (n : ℕ) (hn : N ≤ n) : f n ≤ f N + (N : ℝ) - (n : ℝ) := by
    induction n, hn using Nat.le_induction with
    | base => linarith
    | succ n hn ih =>
      rw [Nat.cast_succ]
      linarith only [ih, hN n hn]
  apply tendsto_atBot.2
  intro b
  filter_upwards [eventually_ge_atTop N,
    (tendsto_atTop.1 (tendsto_natCast_atTop_atTop (R := ℝ))) (f N + (N : ℝ) - b)] with n hn hn'
  linarith only [hlinear n hn, hn']

private theorem walkPath_affine_atBot {δ : ℝ} {e : ℕ → ℝ}
    (h : Tendsto (walkSlope δ e) atTop atBot) (a b : ℝ) :
    Tendsto (fun n : ℕ => a + (n : ℝ) * b + walkPath δ e n) atTop atBot := by
  apply tendsto_atBot_of_steps
  filter_upwards [(tendsto_atBot.1 h) (-b - 1)] with n hn
  rw [walkPath_succ, Nat.cast_succ]
  linarith only [hn, show ((n : ℝ) + 1) * b = (n : ℝ) * b + b by ring]

/-- On both sides of every vertex, the graph goes to minus infinity after any affine tilt. -/
def CoercivePath (z : ℤ → ℝ) : Prop :=
  ∀ (c : ℤ) (s : ℝ),
    Tendsto (fun n : ℕ => z (c + n) - (n : ℝ) * s) atTop atBot ∧
    Tendsto (fun n : ℕ => z (c - n) - (n : ℝ) * s) atTop atBot

theorem bilateralPath_ae_coercive {δ : ℝ} (hδ : δ < 1) :
    ∀ᵐ E ∂bilateralExp, CoercivePath (bilateralPath δ E) := by
  have right (c : ℤ) : ∀ᵐ E ∂bilateralExp,
      Tendsto (walkSlope δ (rightIncrements E c)) atTop atBot := by
    have hinj : Function.Injective (fun n : ℕ => c + 2 + (n : ℤ)) := fun i j h => by dsimp at h; omega
    filter_upwards [bilateralExp_strongLaw _ hinj] with E h
    exact walkSlope_tendsto_atBot hδ h
  have left (c : ℤ) : ∀ᵐ E ∂bilateralExp,
      Tendsto (walkSlope δ (leftIncrements E c)) atTop atBot := by
    have hinj : Function.Injective (fun n : ℕ => c - (n : ℤ)) := fun i j h => by dsimp at h; omega
    filter_upwards [bilateralExp_strongLaw _ hinj] with E h
    exact walkSlope_tendsto_atBot hδ h
  filter_upwards [ae_all_iff.2 right, ae_all_iff.2 left] with E hR hL
  intro c s
  have hw := bilateral_integrated δ E
  constructor
  · convert walkPath_affine_atBot (hR c) (bilateralPath δ E c) (bilateralSlope δ E (c + 1) - s) using 1
    funext n
    rw [(bilateral_right_geometry hw c n).2]
    ring
  · convert walkPath_affine_atBot (hL c) (bilateralPath δ E c) (-bilateralSlope δ E c - s) using 1
    funext n
    rw [(bilateral_left_geometry hw c n).2]
    ring

theorem exists_nat_argmax_of_eventually_le_initial {f : ℕ → ℝ}
    (h : ∀ᶠ n in atTop, f n ≤ f 0) : ∃ n, ∀ m, f m ≤ f n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have hn : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  obtain ⟨n, _, hnmax⟩ := Finset.exists_max_image _ f hn
  refine ⟨n, fun m => ?_⟩
  by_cases hm : m < N + 1
  · exact hnmax m (Finset.mem_range.mpr hm)
  · exact (hN m (by omega)).trans (hnmax 0 (Finset.mem_range.mpr (by omega)))

theorem coercive_has_contact {z : ℤ → ℝ} (hz : CoercivePath z) :
    ∃ c : ℤ, SupportContact z univ c := by
  have hr : Tendsto (fun n : ℕ => z (n : ℤ)) atTop atBot := by
    simpa using (hz 0 0).1
  have hl : Tendsto (fun n : ℕ => z (-(n : ℤ))) atTop atBot := by
    simpa using (hz 0 0).2
  obtain ⟨i, hi⟩ := exists_nat_argmax_of_eventually_le_initial ((tendsto_atBot.1 hr) (z 0))
  obtain ⟨j, hj⟩ := exists_nat_argmax_of_eventually_le_initial ((tendsto_atBot.1 hl) (z 0))
  have hex : ∃ c, ∀ x : ℤ, z x ≤ z c := by
    have hall (x : ℤ) : z x ≤ max (z (i : ℤ)) (z (-(j : ℤ))) := by
      by_cases hx : 0 ≤ x
      · have hx' : (x.toNat : ℤ) = x := by omega
        exact (hx' ▸ hi x.toNat).trans (le_max_left _ _)
      · have hx' : -(((-x).toNat : ℕ) : ℤ) = x := by omega
        exact (hx' ▸ hj (-x).toNat).trans (le_max_right _ _)
    rcases le_total (z (i : ℤ)) (z (-(j : ℤ))) with hh | hh
    · exact ⟨-(j : ℤ), fun x => (hall x).trans_eq (max_eq_right hh)⟩
    · exact ⟨i, fun x => (hall x).trans_eq (max_eq_left hh)⟩
  obtain ⟨c, hc⟩ := hex
  exact ⟨c, mem_univ _, 0, fun x _ => by simpa using hc x⟩

theorem contact_probability_pos {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) (x : ℤ) :
    0 < bilateralExp (globalContactEvent δ x) := by
  apply bot_lt_iff_ne_bot.mpr
  intro hzero
  have hall : ∀ y : ℤ, bilateralExp (globalContactEvent δ y) = 0 := fun y =>
    (contact_probability_stationary hδ y x).trans hzero
  have hnull := measure_iUnion_null hall
  have hae : ∀ᵐ E ∂bilateralExp, E ∈ ⋃ y : ℤ, globalContactEvent δ y := by
    filter_upwards [bilateralPath_ae_coercive hδ'] with E hE
    exact Set.mem_iUnion.mpr (coercive_has_contact hE)
  have hm : bilateralExp (⋃ y : ℤ, globalContactEvent δ y) = 1 := by
    rw [← measure_univ (μ := bilateralExp)]
    exact (ae_iff_measure_eq (p := fun E => E ∈ ⋃ y : ℤ, globalContactEvent δ y)
      (MeasurableSet.iUnion fun y => measurableSet_globalContactEvent δ y).nullMeasurableSet).1 hae
  exact zero_ne_one (hnull.symm.trans hm)

end BorelRenewal
