module

public import BorelRenewal.CylinderLaw
public import BorelRenewal.Intensity
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

@[expose] public section

namespace BorelRenewal

/-- The radius is `Q+1`. The lattice gap at `c+1` is excluded from both
exterior secant corrections. -/
noncomputable def localSignedMargin (δ : ℝ) (Q : ℕ) (c : ℤ) (E : ExpSample) : ℝ :=
  E (c + 1) - (δ + exteriorOffset δ (leftChart E c Q) +
    exteriorOffset δ (rightChart E c Q))

noncomputable def localPositiveMargin (δ : ℝ) (Q : ℕ) (c : ℤ) (E : ExpSample) : ℝ :=
  max (localSignedMargin δ Q c E) 0

@[fun_prop] theorem measurable_localSignedMargin (δ : ℝ) (Q : ℕ) (c : ℤ) :
    Measurable (localSignedMargin δ Q c) := by
  have hl : Measurable (fun E : ExpSample => leftChart E c Q) :=
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hr : Measurable (fun E : ExpSample => rightChart E c Q) :=
    measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  unfold localSignedMargin
  exact (measurable_pi_apply _).sub ((measurable_const.add
    ((measurable_exteriorOffset δ).comp hl)).add ((measurable_exteriorOffset δ).comp hr))

@[fun_prop] theorem measurable_localPositiveMargin (δ : ℝ) (Q : ℕ) (c : ℤ) :
    Measurable (localPositiveMargin δ Q c) :=
  (measurable_localSignedMargin δ Q c).max measurable_const

private theorem singleCut_measurePreserving (n : Fin 0 → ℕ) :
    MeasurePreserving (fun w : MarkedBlocks n × Chart 1 => w.2 0)
      (markedInput n) (expMeasure 1) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  unfold markedInput
  exact (measurePreserving_eval (fun _ : Fin 1 => expMeasure 1) 0).comp measurePreserving_snd

/-- The cut variable retains its rate-one exponential law after the two
exterior charts have been fixed. The same integral gives both tail conventions. -/
private theorem localComparison_tail {δ t : ℝ} (hδ : 0 ≤ δ) (ht : 0 ≤ t)
    (Q : ℕ) (x : ℤ) (strict : Bool) :
    bilateralExp {E | if strict then t < localSignedMargin δ Q x E
      else t ≤ localSignedMargin δ Q x E} = windowBase δ Q * ENNReal.ofReal (Real.exp (-t)) := by
  let c (i : ℕ) := x + (i : ℤ)
  have hc : StrictMono c := fun _ _ h => by dsimp [c]; omega
  let n : Fin 0 → ℕ := Fin.elim0
  let Out := Chart Q × Chart Q
  let a (u : Out) := exteriorOffset δ u.1
  let b (u : Out) := exteriorOffset δ u.2
  let d (u : Out) := δ + a u + b u + t
  let T : Set (Out × (MarkedBlocks n × Chart 1)) :=
    {w | if strict then d w.1 < w.2.2 0 else d w.1 ≤ w.2.2 0}
  have ha : Measurable a := (measurable_exteriorOffset δ).comp measurable_fst
  have hb : Measurable b := (measurable_exteriorOffset δ).comp measurable_snd
  have hd : Measurable d := ((measurable_const.add ha).add hb).add measurable_const
  have heval : Measurable (fun w : Out × (MarkedBlocks n × Chart 1) => w.2.2 0) := by
    exact (measurable_pi_apply (0 : Fin 1)).comp (measurable_snd.comp measurable_snd)
  have hT : MeasurableSet T := by
    cases strict
    · exact measurableSet_le (hd.comp measurable_fst) heval
    · exact measurableSet_lt (hd.comp measurable_fst) heval
  have hset : {E | if strict then t < localSignedMargin δ Q x E
      else t ≤ localSignedMargin δ Q x E} = (windowRead n c Q) ⁻¹' T := by
    ext E
    change (if strict then t < localSignedMargin δ Q x E else t ≤ localSignedMargin δ Q x E) ↔
      (if strict then d (leftChart E (c 0) Q, rightChart E (c 0) Q) < E (c 0 + 1)
        else d (leftChart E (c 0) Q, rightChart E (c 0) Q) ≤ E (c 0 + 1))
    cases strict <;> simp [c, d, a, b, localSignedMargin] <;> constructor <;> intro h <;> linarith
  let : IsProbabilityMeasure (markedInput n) := by unfold markedInput; infer_instance
  rw [hset, (windowRead_measurePreserving n hc (fun i => i.elim0) Q).measure_preimage
    hT.nullMeasurableSet, Measure.prod_apply hT]
  have hsection (u : Out) : markedInput n (Prod.mk u ⁻¹' T) =
      ENNReal.ofReal (Real.exp (-(δ + a u + b u))) * ENNReal.ofReal (Real.exp (-t)) := by
    have hpos : 0 ≤ d u := by
      dsimp [d, a, b]
      linarith only [hδ, ht, exteriorOffset_nonneg δ u.1, exteriorOffset_nonneg δ u.2]
    have ht' : markedInput n (Prod.mk u ⁻¹' T) = ENNReal.ofReal (Real.exp (-(d u))) := by
      cases strict
      · rw [show Prod.mk u ⁻¹' T = (fun w : MarkedBlocks n × Chart 1 => w.2 0) ⁻¹' Ici (d u) from rfl,
          (singleCut_measurePreserving n).measure_preimage measurableSet_Ici.nullMeasurableSet,
          expMeasure_one_Ici hpos]
      · rw [show Prod.mk u ⁻¹' T = (fun w : MarkedBlocks n × Chart 1 => w.2 0) ⁻¹' Ioi (d u) from rfl,
          (singleCut_measurePreserving n).measure_preimage measurableSet_Ioi.nullMeasurableSet,
          expMeasure_one_Ioi hpos]
    rw [ht', ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    dsimp [d]
    ring
  simp_rw [hsection]
  have hfun : Measurable (fun u : Out => ENNReal.ofReal (Real.exp (-(δ + a u + b u)))) :=
    (((measurable_const.add ha).add hb).neg.exp).ennreal_ofReal
  rw [lintegral_mul_const _ hfun]
  rfl

theorem localSignedMargin_tail {δ t : ℝ} (hδ : 0 ≤ δ) (ht : 0 ≤ t) (Q : ℕ) (x : ℤ) :
    bilateralExp {E | t ≤ localSignedMargin δ Q x E} =
      windowBase δ Q * ENNReal.ofReal (Real.exp (-t)) :=
  localComparison_tail hδ ht Q x false

theorem localSignedMargin_strict_tail {δ t : ℝ} (hδ : 0 ≤ δ) (ht : 0 ≤ t) (Q : ℕ) (x : ℤ) :
    bilateralExp {E | t < localSignedMargin δ Q x E} =
      windowBase δ Q * ENNReal.ofReal (Real.exp (-t)) :=
  localComparison_tail hδ ht Q x true

theorem localSignedMargin_nonnegative_level_null {δ t : ℝ} (hδ : 0 ≤ δ) (ht : 0 ≤ t)
    (Q : ℕ) (x : ℤ) : bilateralExp {E | localSignedMargin δ Q x E = t} = 0 := by
  let A : Set ExpSample := {E | t ≤ localSignedMargin δ Q x E}
  let B : Set ExpSample := {E | t < localSignedMargin δ Q x E}
  have hB : MeasurableSet B := measurableSet_lt measurable_const (measurable_localSignedMargin ..)
  have hBA : B ⊆ A := by
    intro E h
    change t < localSignedMargin δ Q x E at h
    change t ≤ localSignedMargin δ Q x E
    exact h.le
  have he : {E | localSignedMargin δ Q x E = t} = A \ B := by
    ext E
    change (localSignedMargin δ Q x E = t) ↔ _
    simp only [A, B, Set.mem_sdiff, Set.mem_ofPred_eq, not_lt]
    exact ⟨fun h => ⟨h.symm.le, h.le⟩, fun h => le_antisymm h.2 h.1⟩
  rw [he, measure_sdiff hBA hB.nullMeasurableSet (measure_ne_top _ _)]
  change bilateralExp {E | t ≤ localSignedMargin δ Q x E} -
    bilateralExp {E | t < localSignedMargin δ Q x E} = 0
  rw [localSignedMargin_tail hδ ht, localSignedMargin_strict_tail hδ ht, tsub_self]

theorem localSignedMargin_positive_mean {δ : ℝ} (hδ : 0 ≤ δ) (Q : ℕ) (x : ℤ) :
    ∫⁻ E, ENNReal.ofReal (localPositiveMargin δ Q x E) ∂bilateralExp = windowBase δ Q := by
  rw [lintegral_eq_lintegral_meas_le bilateralExp (f := localPositiveMargin δ Q x)
    (Eventually.of_forall fun _ => le_max_right _ _)
    (measurable_localPositiveMargin δ Q x).aemeasurable]
  have hmass (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
      bilateralExp {E | t ≤ localPositiveMargin δ Q x E} =
        windowBase δ Q * ENNReal.ofReal (Real.exp (-t)) := by
    have he : {E | t ≤ localPositiveMargin δ Q x E} = {E | t ≤ localSignedMargin δ Q x E} := by
      ext E
      simp [localPositiveMargin, le_max_iff, not_le.mpr ht]
    rw [he, localSignedMargin_tail hδ ht.le]
  rw [setLIntegral_congr_fun measurableSet_Ioi hmass, lintegral_const_mul _ (by fun_prop)]
  have hpdf : ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) = 1 := by
    have he (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) :
        ENNReal.ofReal (Real.exp (-t)) = exponentialPDF 1 t := by
      rw [exponentialPDF_of_nonneg (show 0 ≤ t from ht.le)]
      simp
    rw [setLIntegral_congr_fun measurableSet_Ioi he]
    have h := expMeasure_one_Ioi (x := 0) le_rfl
    rw [expMeasure_one_eq_withDensity, withDensity_apply _ measurableSet_Ioi] at h
    simpa using h
  rw [hpdf, mul_one]

theorem localSignedMargin_small_band_le {δ η : ℝ} (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (Q : ℕ) (x : ℤ) :
    bilateralExp {E | 0 ≤ localSignedMargin δ Q x E ∧ localSignedMargin δ Q x E ≤ η} ≤
      ENNReal.ofReal η := by
  let A : Set ExpSample := {E | 0 ≤ localSignedMargin δ Q x E}
  let B : Set ExpSample := {E | η < localSignedMargin δ Q x E}
  have hB : MeasurableSet B := measurableSet_lt measurable_const (measurable_localSignedMargin ..)
  have hBA : B ⊆ A := fun _ h => hη.trans (le_of_lt h)
  have he : {E | 0 ≤ localSignedMargin δ Q x E ∧ localSignedMargin δ Q x E ≤ η} = A \ B := by
    ext E
    simp [A, B, not_lt]
  have hA : bilateralExp A = windowBase δ Q := by
    simpa [A] using localSignedMargin_tail hδ (t := 0) le_rfl Q x
  have hd : windowBase δ Q ≤ 1 := by
    rw [← hA, ← measure_univ (μ := bilateralExp)]
    exact measure_mono (subset_univ _)
  have hBval : bilateralExp B = windowBase δ Q * ENNReal.ofReal (Real.exp (-η)) :=
    localSignedMargin_strict_tail hδ hη Q x
  rw [he, measure_sdiff hBA hB.nullMeasurableSet (measure_ne_top _ _), hA, hBval]
  calc
    _ = windowBase δ Q * (1 - ENNReal.ofReal (Real.exp (-η))) := by
      rw [ENNReal.mul_sub (fun _ _ => ne_top_of_le_ne_top ENNReal.one_ne_top hd), mul_one]
    _ ≤ 1 * (1 - ENNReal.ofReal (Real.exp (-η))) := mul_le_mul_left hd _
    _ ≤ ENNReal.ofReal η := by
      rw [one_mul, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (Real.exp_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (by linarith only [Real.add_one_le_exp (-η)])

theorem localPositiveMargin_mean_tendsto {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (x : ℤ) :
    Tendsto (fun Q => ∫⁻ E, ENNReal.ofReal (localPositiveMargin δ Q x E) ∂bilateralExp)
      atTop (𝓝 (ENNReal.ofReal (1 - δ))) := by
  simp_rw [localSignedMargin_positive_mean hδ.le]
  rw [← contact_probability_eq hδ hδ' x]
  exact windowBase_tendsto δ hδ.le x

noncomputable def localLeftSecantInf (Z : ℤ → ℝ) (Q : ℕ) (c : ℤ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty (α := Fin (Q + 1)))
    (fun j => secant Z c (c - ((j.val + 1 : ℕ) : ℤ)))

noncomputable def localRightSecantSup (Z : ℤ → ℝ) (Q : ℕ) (c : ℤ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty (α := Fin (Q + 1)))
    (fun j => secant Z c (c + ((j.val + 1 : ℕ) : ℤ)))

theorem bilateral_window_exterior_slopes {δ : ℝ} {E : ExpSample} {S Z : ℤ → ℝ}
    (h : BilateralIntegratedWalk δ E S Z) (Q : ℕ) (c : ℤ) :
    localLeftSecantInf Z Q c = S c - exteriorOffset δ (leftChart E c Q) ∧
    localRightSecantSup Z Q c = S (c + 1) + exteriorOffset δ (rightChart E c Q) := by
  have hl (j : Fin (Q + 1)) : secant Z c (c - ((j.val + 1 : ℕ) : ℤ)) =
      S c - finitePath δ (leftChart E c Q) (j.val + 1) / ((j.val + 1 : ℕ) : ℝ) := by
    rw [secant, (bilateral_left_geometry h c (j.val + 1)).2,
      (walk_restrict δ _ Q).2 _ (by omega)]
    change (Z c + _ * (-S c) + finitePath δ (leftChart E c Q) (j.val + 1) - Z c) / _ = _
    rw [show (((c - ((j.val + 1 : ℕ) : ℤ) : ℤ) : ℝ) - (c : ℝ)) = -((j.val + 1 : ℕ) : ℝ) by
      push_cast; ring]
    field_simp [show ((j.val + 1 : ℕ) : ℝ) ≠ 0 by positivity]; ring
  have hr (j : Fin (Q + 1)) : secant Z c (c + ((j.val + 1 : ℕ) : ℤ)) =
      S (c + 1) + finitePath δ (rightChart E c Q) (j.val + 1) / ((j.val + 1 : ℕ) : ℝ) := by
    rw [secant, (bilateral_right_geometry h c (j.val + 1)).2,
      (walk_restrict δ _ Q).2 _ (by omega)]
    change (Z c + _ * S (c + 1) + finitePath δ (rightChart E c Q) (j.val + 1) - Z c) / _ = _
    rw [show (((c + ((j.val + 1 : ℕ) : ℤ) : ℤ) : ℝ) - (c : ℝ)) = ((j.val + 1 : ℕ) : ℝ) by
      push_cast; ring]
    field_simp [show ((j.val + 1 : ℕ) : ℝ) ≠ 0 by positivity]; ring
  constructor
  · have he (r : ℝ) : r ≤ localLeftSecantInf Z Q c ↔
        r ≤ S c - exteriorOffset δ (leftChart E c Q) := by
      rw [localLeftSecantInf, Finset.le_inf'_iff, le_sub_comm, exteriorOffset, Finset.sup'_le_iff]
      simp only [hl, le_sub_comm]
    exact le_antisymm ((he _).mp le_rfl) ((he _).mpr le_rfl)
  · have he (r : ℝ) : localRightSecantSup Z Q c ≤ r ↔
        S (c + 1) + exteriorOffset δ (rightChart E c Q) ≤ r := by
      rw [localRightSecantSup, Finset.sup'_le_iff, ← le_sub_iff_add_le', exteriorOffset,
        Finset.sup'_le_iff]
      simp only [hr, ← le_sub_iff_add_le']
    exact le_antisymm ((he _).mpr le_rfl) ((he _).mp le_rfl)

theorem localSignedMargin_eq_secants (δ : ℝ) (Q : ℕ) (c : ℤ) (E : ExpSample) :
    localSignedMargin δ Q c E = localLeftSecantInf (bilateralPath δ E) Q c -
      localRightSecantSup (bilateralPath δ E) Q c := by
  have h := bilateral_integrated δ E
  obtain ⟨hl, hr⟩ := bilateral_window_exterior_slopes h Q c
  have hcut := (h.2.2 (c + 1)).1
  rw [show c + 1 - 1 = c by omega] at hcut
  rw [localSignedMargin, hl, hr]
  linarith only [hcut]

end BorelRenewal
