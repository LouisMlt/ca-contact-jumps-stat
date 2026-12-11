module

public import BorelRenewal.WindowLaw
import Mathlib.Tactic.FunProp

open Set MeasureTheory Filter
open scoped ENNReal BigOperators Topology

@[expose] public section

namespace BorelRenewal

noncomputable def globalContactEvent (δ : ℝ) (x : ℤ) : Set ExpSample :=
  {E | SupportContact (bilateralPath δ E) univ x}

def globalHullWord (δ : ℝ) (c : ℕ → ℤ) (k : ℕ) : Set ExpSample :=
  {E | HullWord (bilateralPath δ E) univ c k}

theorem measurableSet_contact {Ω : Type*} [MeasurableSpace Ω] {z : Ω → ℤ → ℝ}
    (hz : ∀ x, Measurable (fun w => z w x)) {D : Set ℤ} (i : ℤ)
    (hi : i ∈ D) (hl : ∃ x ∈ D, x < i) (hr : ∃ x ∈ D, i < x) :
    MeasurableSet {w | SupportContact (z w) D i} := by
  simp only [supportContact_iff_secants _ D i hi hl hr, Set.ofPred_forall]
  refine MeasurableSet.iInter fun a => MeasurableSet.iInter fun ha => ?_
  refine MeasurableSet.iInter fun b => MeasurableSet.iInter fun hb => ?_
  refine MeasurableSet.iInter fun hL => MeasurableSet.iInter fun hR => ?_
  unfold secant
  exact measurableSet_le ((hz b).fun_sub (hz i) |>.div_const _)
    ((hz a).fun_sub (hz i) |>.div_const _)

theorem measurableSet_hullWord {Ω : Type*} [MeasurableSpace Ω] {z : Ω → ℤ → ℝ}
    (hz : ∀ x, Measurable (fun w => z w x)) {D : Set ℤ} (c : ℕ → ℤ) (k : ℕ)
    (hD : ∀ i ≤ k, c i ∈ D) (hl : ∀ i ≤ k, ∃ a ∈ D, a < c i)
    (hr : ∀ i ≤ k, ∃ a ∈ D, c i < a) :
    MeasurableSet {w | HullWord (z w) D c k} := by
  simp only [HullWord, Set.ofPred_and, Set.ofPred_forall]
  refine MeasurableSet.inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi =>
    measurableSet_contact hz _ (hD i hi) (hl i hi) (hr i hi)) ?_
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_
  refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
  unfold intChord intChordSlope secant
  exact measurableSet_le (hz j) ((hz (c i)).fun_add
    (measurable_const.fun_mul (((hz (c (i + 1))).fun_sub (hz (c i))).div_const _)))

theorem measurableSet_globalContactEvent (δ : ℝ) (x : ℤ) :
    MeasurableSet (globalContactEvent δ x) :=
  measurableSet_contact (measurable_bilateralPath δ) x (mem_univ _)
    ⟨x - 1, mem_univ _, by omega⟩ ⟨x + 1, mem_univ _, by omega⟩

theorem measurableSet_globalHullWord (δ : ℝ) (c : ℕ → ℤ) (k : ℕ) :
    MeasurableSet (globalHullWord δ c k) :=
  measurableSet_hullWord (measurable_bilateralPath δ) c k (fun _ _ => mem_univ _)
    (fun i _ => ⟨c i - 1, mem_univ _, by omega⟩) (fun i _ => ⟨c i + 1, mem_univ _, by omega⟩)

theorem measurableSet_windowHullWord (δ : ℝ) {c : ℕ → ℤ} (hc : StrictMono c) (k Q : ℕ) :
    MeasurableSet (windowHullWord δ c k Q) := by
  apply measurableSet_hullWord (measurable_bilateralPath δ)
  all_goals
    intro i hi
    have h0 := hc.monotone (Nat.zero_le i)
    have hk := hc.monotone hi
  · exact ⟨by omega, by omega⟩
  · exact ⟨c i - 1, ⟨by omega, by omega⟩, by omega⟩
  · exact ⟨c i + 1, ⟨by omega, by omega⟩, by omega⟩

private theorem hullWord_restrict {z : ℤ → ℝ} {A B : Set ℤ} {c : ℕ → ℤ} {k : ℕ}
    (hA : ∀ i ≤ k, c i ∈ A) (hAB : A ⊆ B) (h : HullWord z B c k) :
    HullWord z A c k :=
  ⟨fun i hi => supportContact_mono_domain (hA i hi) hAB (h.1 i hi),
    fun i hi j hj => h.2 i hi j (hAB hj)⟩

theorem globalHullWord_eq_iInter (δ : ℝ) {c : ℕ → ℤ} (hc : StrictMono c) (k : ℕ) :
    globalHullWord δ c k = ⋂ Q : ℕ, windowHullWord δ c k Q := by
  ext E
  simp only [Set.mem_iInter]
  have hA (Q i : ℕ) (hi : i ≤ k) : c i ∈ wordWindow c k Q := by
    have h0 := hc.monotone (Nat.zero_le i)
    have hk := hc.monotone hi
    exact ⟨by omega, by omega⟩
  change HullWord _ univ c k ↔ ∀ Q, HullWord _ (wordWindow c k Q) c k
  constructor
  · exact fun hw Q => hullWord_restrict (hA Q) (subset_univ _) hw
  · intro hw
    constructor
    · intro i hi
      rw [supportContact_univ_iff_windows]
      intro Q
      have h0 := hc.monotone (Nat.zero_le i)
      have hk := hc.monotone hi
      exact supportContact_mono_domain ⟨by omega, by omega⟩
        (Icc_subset_Icc (by omega) (by omega)) ((hw Q).1 i hi)
    · intro i hi j _
      let Q := ((c 0 - j).toNat + (j - c k).toNat)
      exact (hw Q).2 i hi j ⟨by dsimp [Q]; omega, by dsimp [Q]; omega⟩

theorem windowHullWord_tendsto (δ : ℝ) {c : ℕ → ℤ} (hc : StrictMono c) (k : ℕ) :
    Tendsto (fun Q => bilateralExp (windowHullWord δ c k Q)) atTop
      (𝓝 (bilateralExp (globalHullWord δ c k))) := by
  rw [globalHullWord_eq_iInter δ hc k]
  apply tendsto_measure_iInter_atTop (fun Q => (measurableSet_windowHullWord δ hc k Q).nullMeasurableSet)
  · intro p q hp E hE
    have hA (i : ℕ) (hi : i ≤ k) : c i ∈ wordWindow c k p := by
      have h0 := hc.monotone (Nat.zero_le i)
      have hk := hc.monotone hi
      exact ⟨by omega, by omega⟩
    exact hullWord_restrict hA (Icc_subset_Icc (by omega) (by omega)) hE
  · exact ⟨0, measure_ne_top _ _⟩

theorem globalHullWord_zero (δ : ℝ) (c : ℕ → ℤ) :
    globalHullWord δ c 0 = globalContactEvent δ (c 0) := by
  ext E
  simp [globalHullWord, globalContactEvent, HullWord]

theorem windowBase_tendsto (δ : ℝ) (hδ : 0 ≤ δ) (x : ℤ) :
    Tendsto (windowBase δ) atTop (𝓝 (bilateralExp (globalContactEvent δ x))) := by
  let c (i : ℕ) := x + (i : ℤ)
  have hc : StrictMono c := fun i j hij => by
    dsimp [c]
    omega
  have h := windowHullWord_tendsto δ hc 0
  rw [globalHullWord_zero] at h
  have hQ (Q : ℕ) : bilateralExp (windowHullWord δ c 0 Q) = windowBase δ Q := by
    simpa using windowWord_probability Fin.elim0 hδ hc (fun i => i.elim0) Q
  simpa only [hQ, c, Nat.cast_zero, add_zero] using h

/-- Infinite-hull cylinder masses, for any number of consecutive marked faces.
The origin may be placed at any cut in the word. -/
theorem global_word_probability {k : ℕ} (n : Fin k → ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    {c : ℕ → ℤ} (hc : StrictMono c)
    (hlen : ∀ i : Fin k, c (i.val + 1) = c i.val + (n i : ℤ) + 1) (x : ℤ) :
    bilateralExp (globalHullWord δ c k) =
      bilateralExp (globalContactEvent δ x) * ∏ i, borelMass δ (n i) := by
  have h := windowHullWord_tendsto δ hc k
  simp_rw [windowWord_probability n hδ hc hlen] at h
  have hf : (∏ i, borelMass δ (n i)) ≠ ∞ := ENNReal.prod_ne_top (by
    intro i _
    exact ENNReal.ofReal_ne_top)
  have hl := (ENNReal.continuous_mul_const hf).continuousAt.tendsto.comp (windowBase_tendsto δ hδ x)
  exact tendsto_nhds_unique h hl

theorem contact_probability_stationary {δ : ℝ} (hδ : 0 ≤ δ) (i j : ℤ) :
    bilateralExp (globalContactEvent δ i) = bilateralExp (globalContactEvent δ j) :=
  tendsto_nhds_unique (windowBase_tendsto δ hδ i) (windowBase_tendsto δ hδ j)

end BorelRenewal
