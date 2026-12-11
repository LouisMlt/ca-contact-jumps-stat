module

public import BorelRenewal.Renewal
import Mathlib.Probability.StrongLaw
import Mathlib.Tactic.FunProp

open Set MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology

@[expose] public section

namespace BorelRenewal

theorem borelDistribution_length_lintegral {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    (∫⁻ n : ℕ, (n + 1 : ℕ) ∂borelDistribution δ) = ENNReal.ofReal (1 / (1 - δ)) := by
  rw [lintegral_countable']
  simp_rw [borelDistribution_singleton]
  exact borelMass_mean hδ hδ'

theorem borelDistribution_length_integrable {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    Integrable (fun n : ℕ => ((n + 1 : ℕ) : ℝ)) (borelDistribution δ) := by
  refine ⟨(measurable_of_countable _).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => Nat.cast_nonneg _)).2 ?_⟩
  simp_rw [ENNReal.ofReal_natCast]
  rw [borelDistribution_length_lintegral hδ hδ']
  exact ENNReal.ofReal_lt_top

theorem borelDistribution_length_mean {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    (∫ n : ℕ, ((n + 1 : ℕ) : ℝ) ∂borelDistribution δ) = 1 / (1 - δ) := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun _ => Nat.cast_nonneg _))
    (borelDistribution_length_integrable hδ hδ').aestronglyMeasurable]
  simp_rw [ENNReal.ofReal_natCast]
  rw [borelDistribution_length_lintegral hδ hδ',
    ENNReal.toReal_ofReal (div_nonneg zero_le_one (sub_nonneg.mpr hδ'.le))]

/-- Strong law for an integrable function of successive Palm gap sizes. The
injective selector allows either direction and any deterministic subsequence. -/
theorem palm_skip_strongLaw {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) (a : ℤ)
    (g : ℕ → ℤ) (hg : Function.Injective g) (f : ℕ → ℝ)
    (hf : Integrable f (borelDistribution δ)) :
    ∀ᵐ E ∂palmMeasure δ a, Tendsto
      (fun n : ℕ => (∑ i ∈ Finset.range n, f (skippedAt δ a E (g i))) / (n : ℝ))
      atTop (𝓝 (∫ j, f j ∂borelDistribution δ)) := by
  let μ := palmMeasure δ a
  let V (i : ℕ) (E : ExpSample) := skippedAt δ a E (g i)
  let X (i : ℕ) (E : ExpSample) := f (V i E)
  have hm (i : ℕ) : MeasurePreserving (V i) μ (borelDistribution δ) :=
    ⟨measurable_skippedAt δ a _, palm_borel_marginal hδ hδ' a _⟩
  have hX (i : ℕ) : Measurable (X i) := (measurable_of_countable f).comp (hm i).measurable
  have hmap (i : ℕ) : μ.map (X i) = (borelDistribution δ).map f := by
    rw [show X i = f ∘ V i from rfl, ← Measure.map_map (measurable_of_countable f) (hm i).measurable, (hm i).map_eq]
  have hi : ∀ i, IdentDistrib (X i) (X 0) μ μ := fun i =>
    ⟨(hX i).aemeasurable, (hX 0).aemeasurable, (hmap i).trans (hmap 0).symm⟩
  have hind := (palm_borel_iid hδ hδ' a).precomp hg
  have h := strong_law_ae_real X ((hm 0).integrable_comp_of_integrable hf)
    (fun i j hij => (hind.indepFun hij).comp (measurable_of_countable f) (measurable_of_countable f)) hi
  have he : (∫ E, X 0 E ∂μ) = ∫ j, f j ∂borelDistribution δ := by
    change (∫ E, f (V 0 E) ∂μ) = _
    rw [← integral_map (hm 0).measurable.aemeasurable
      (measurable_of_countable f).aestronglyMeasurable, (hm 0).map_eq]
  rwa [he] at h

noncomputable def skipIndicator (n j : ℕ) : ℝ := if j = n then 1 else 0

private theorem skipIndicator_integral {δ : ℝ} (n : ℕ) :
    (∫ j, skipIndicator n j ∂borelDistribution δ) = (borelMass δ n).toReal := by
  let f : ℕ → ℝ := fun _ => 1
  have he : skipIndicator n = ({n} : Set ℕ).indicator f := by
    funext j
    simp [skipIndicator, Set.indicator_apply, f]
  rw [he, integral_indicator_const _ (measurableSet_singleton _), smul_eq_mul, mul_one,
    measureReal_def, borelDistribution_singleton]

theorem palm_skip_frequency {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) (a : ℤ)
    (g : ℕ → ℤ) (hg : Function.Injective g) :
    ∀ᵐ E ∂palmMeasure δ a, ∀ n : ℕ, Tendsto
      (fun N : ℕ => (∑ i ∈ Finset.range N, skipIndicator n (skippedAt δ a E (g i))) / (N : ℝ))
      atTop (𝓝 (borelMass δ n).toReal) := by
  let : IsProbabilityMeasure (borelDistribution δ) := borelDistribution_isProbability hδ hδ'
  rw [ae_all_iff]
  intro n
  have hf : Integrable (skipIndicator n) (borelDistribution δ) :=
    Integrable.mono' (integrable_const (1 : ℝ))
      (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ fun j => by
        unfold skipIndicator
        split_ifs <;> simp)
  simpa only [skipIndicator_integral] using (palm_skip_strongLaw hδ hδ' a g hg _ hf)

theorem palm_zero_skip_frequency {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) (a : ℤ)
    (g : ℕ → ℤ) (hg : Function.Injective g) :
    ∀ᵐ E ∂palmMeasure δ a, Tendsto
      (fun N : ℕ => (∑ i ∈ Finset.range N, skipIndicator 0 (skippedAt δ a E (g i))) / (N : ℝ))
      atTop (𝓝 (Real.exp (-δ))) := by
  filter_upwards [palm_skip_frequency hδ hδ' a g hg] with E hE
  simpa only [borelMass_zero_skip, ENNReal.toReal_ofReal (Real.exp_nonneg _)] using hE 0

theorem palm_contact_growth {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (a : ℤ) :
    ∀ᵐ E ∂palmMeasure δ a, Tendsto
      (fun N : ℕ => ((contactAt (bilateralPath δ E) a (N : ℤ) - a : ℤ) : ℝ) / (N : ℝ))
      atTop (𝓝 (1 / (1 - δ))) := by
  have hinj : Function.Injective (fun i : ℕ => (i : ℤ)) := fun i j h => by
    change (i : ℤ) = (j : ℤ) at h
    omega
  have h := palm_skip_strongLaw hδ.le hδ' a _ hinj (fun n => ((n + 1 : ℕ) : ℝ))
    (borelDistribution_length_integrable hδ hδ')
  rw [borelDistribution_length_mean hδ hδ'] at h
  filter_upwards [h, palmMeasure_ae_consecutive hδ' a] with E hE hs
  have he (N : ℕ) :
      ((contactAt (bilateralPath δ E) a (N : ℤ) - a : ℤ) : ℝ) =
        ∑ i ∈ Finset.range N, ((skippedAt δ a E (i : ℤ) + 1 : ℕ) : ℝ) := by
    induction N with
    | zero => simp
    | succ N ih =>
      let z := bilateralPath δ E
      have hgt := (hs (N : ℤ)).1
      have hn : ((N + 1 : ℕ) : ℤ) = (N : ℤ) + 1 := by omega
      have hstep : ((skippedAt δ a E (N : ℤ) + 1 : ℕ) : ℤ) =
          contactAt z a ((N : ℤ) + 1) - contactAt z a (N : ℤ) := by
        unfold skippedAt
        change contactAt z a (N : ℤ) < contactAt z a ((N : ℤ) + 1) at hgt
        change ((Int.toNat (contactAt z a ((N : ℤ) + 1) - contactAt z a (N : ℤ) - 1) + 1 : ℕ) : ℤ) = _
        omega
      have hstep' : ((skippedAt δ a E (N : ℤ) + 1 : ℕ) : ℝ) =
          ((contactAt z a ((N : ℤ) + 1) - contactAt z a (N : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast hstep
      rw [Finset.sum_range_succ, ← ih, hstep', hn]
      push_cast
      ring
  simpa only [he] using hE

/-- A property holding for every site under its Palm law holds almost surely at
all contacts in the original process. -/
theorem ae_for_all_contacts_of_palm {δ : ℝ} {P : ExpSample → ℤ → Prop}
    (h : ∀ a, ∀ᵐ E ∂palmMeasure δ a, P E a) :
    ∀ᵐ E ∂bilateralExp, ∀ a, E ∈ globalContactEvent δ a → P E a := by
  rw [ae_all_iff]
  intro a
  have hne : (bilateralExp (globalContactEvent δ a))⁻¹ ≠ 0 := by
    exact ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)
  have ha : ∀ᵐ E ∂bilateralExp.restrict (globalContactEvent δ a), P E a :=
    (Measure.ae_ennreal_smul_measure_iff hne).mp (h a)
  exact ae_imp_of_ae_restrict ha

theorem ae_zero_skip_frequency_at_contacts {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (g : ℕ → ℤ) (hg : Function.Injective g) :
    ∀ᵐ E ∂bilateralExp, ∀ a, E ∈ globalContactEvent δ a → Tendsto
      (fun N : ℕ => (∑ i ∈ Finset.range N, skipIndicator 0 (skippedAt δ a E (g i))) / (N : ℝ))
      atTop (𝓝 (Real.exp (-δ))) :=
  ae_for_all_contacts_of_palm (fun a => palm_zero_skip_frequency hδ hδ' a g hg)

end BorelRenewal
