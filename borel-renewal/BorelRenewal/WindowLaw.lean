module

public import BorelRenewal.Window
import Mathlib.Tactic.FunProp

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

@[expose] public section

namespace BorelRenewal

abbrev MarkedLabels {k : ℕ} (n : Fin k → ℕ) :=
  (Σ i, Fin (n i)) ⊕ Fin (k + 1)

abbrev WindowLabels {k : ℕ} (n : Fin k → ℕ) (Q : ℕ) :=
  (Fin Q ⊕ Fin Q) ⊕ MarkedLabels n

def markIndex {k : ℕ} {n : Fin k → ℕ} (c : ℕ → ℤ) : MarkedLabels n → ℤ
  | .inl ⟨i, j⟩ => c i.val + 2 + j.val
  | .inr i => c i.val + 1

def windowIndex {k Q : ℕ} {n : Fin k → ℕ} (c : ℕ → ℤ) : WindowLabels n Q → ℤ
  | .inl (.inl j) => c 0 - j.val
  | .inl (.inr j) => c k + 2 + j.val
  | .inr j => markIndex c j

private theorem markIndex_inside {k : ℕ} {n : Fin k → ℕ} {c : ℕ → ℤ}
    (hlen : ∀ i : Fin k, c (i.val + 1) = c i.val + (n i : ℤ) + 1)
    (i : Fin k) (j : Fin (n i)) :
    c i.val + 1 < markIndex c (.inl ⟨i, j⟩ : MarkedLabels n) ∧
      markIndex c (.inl ⟨i, j⟩ : MarkedLabels n) < c (i.val + 1) + 1 := by
  simp only [markIndex, hlen i]
  omega

private theorem markIndex_bounds {k : ℕ} {n : Fin k → ℕ} {c : ℕ → ℤ}
    (hc : StrictMono c) (hlen : ∀ i : Fin k, c (i.val + 1) = c i.val + (n i : ℤ) + 1)
    (x : MarkedLabels n) : c 0 + 1 ≤ markIndex c x ∧ markIndex c x ≤ c k + 1 := by
  rcases x with ⟨i, j⟩ | i
  · have h := markIndex_inside hlen i j
    have hl := hc.monotone (Nat.zero_le i.val)
    have hr := hc.monotone (show i.val + 1 ≤ k by omega)
    omega
  · have hl := hc.monotone (Nat.zero_le i.val)
    have hr := hc.monotone (show i.val ≤ k by omega)
    simp only [markIndex]
    omega

private theorem markIndex_injective {k : ℕ} {n : Fin k → ℕ} {c : ℕ → ℤ}
    (hc : StrictMono c) (hlen : ∀ i : Fin k, c (i.val + 1) = c i.val + (n i : ℤ) + 1) :
    Function.Injective (markIndex (n := n) c) := by
  have hin (i : Fin k) (j : Fin (n i)) (b : Fin (k + 1)) :
      markIndex c (.inl ⟨i, j⟩ : MarkedLabels n) ≠ c b.val + 1 := by
    intro he
    have h := markIndex_inside hlen i j
    by_cases hb : b.val ≤ i.val
    · have hh := hc.monotone hb
      omega
    · have hh : c (i.val + 1) ≤ c b.val := hc.monotone (by omega)
      omega
  rintro (⟨a, x⟩ | a) (⟨b, y⟩ | b) he
  · have hab : a = b := by
      apply Fin.ext
      by_contra hne
      have hx := markIndex_inside hlen a x
      have hy := markIndex_inside hlen b y
      rcases lt_or_gt_of_ne hne with h | h
      · have hh : c (a.val + 1) ≤ c b.val := hc.monotone (by omega)
        omega
      · have hh : c (b.val + 1) ≤ c a.val := hc.monotone (by omega)
        omega
    subst b
    have hxy : x = y := Fin.ext (by simp only [markIndex] at he; omega)
    subst y
    rfl
  · exact (hin a x b he).elim
  · exact (hin b y a he.symm).elim
  · have hab : a = b := by
      apply Fin.ext
      apply hc.injective
      simp only [markIndex] at he
      omega
    subst b
    rfl

theorem windowIndex_injective {k Q : ℕ} {n : Fin k → ℕ} {c : ℕ → ℤ}
    (hc : StrictMono c) (hlen : ∀ i : Fin k, c (i.val + 1) = c i.val + (n i : ℤ) + 1) :
    Function.Injective (windowIndex (Q := Q) (n := n) c) := by
  have hm := hc.monotone (Nat.zero_le k)
  rintro ((i | i) | i) ((j | j) | j) he
  · have hij : i = j := Fin.ext (by simp only [windowIndex] at he; omega)
    subst j
    rfl
  · simp only [windowIndex] at he
    omega
  · have h := (markIndex_bounds hc hlen j).1
    simp only [windowIndex] at he
    omega
  · simp only [windowIndex] at he
    omega
  · have hij : i = j := Fin.ext (by simp only [windowIndex] at he; omega)
    subst j
    rfl
  · have h := (markIndex_bounds hc hlen j).2
    simp only [windowIndex] at he
    omega
  · have h := (markIndex_bounds hc hlen i).1
    simp only [windowIndex] at he
    omega
  · have h := (markIndex_bounds hc hlen i).2
    simp only [windowIndex] at he
    omega
  · rw [markIndex_injective hc hlen he]

def windowRead {k : ℕ} (n : Fin k → ℕ) (c : ℕ → ℤ) (Q : ℕ)
    (E : ExpSample) : (Chart Q × Chart Q) × (MarkedBlocks n × Chart (k + 1)) :=
  ((leftChart E (c 0) Q, rightChart E (c k) Q), (markedCharts n E c, markedCuts E c k))

theorem windowRead_measurePreserving {k : ℕ} (n : Fin k → ℕ) {c : ℕ → ℤ} (hc : StrictMono c)
    (hlen : ∀ i : Fin k, c (i.val + 1) = c i.val + (n i : ℤ) + 1) (Q : ℕ) :
    MeasurePreserving (windowRead n c Q) bilateralExp
      (((iidExp Q).prod (iidExp Q)).prod (markedInput n)) := by
  classical
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  let e := expMeasure 1
  let read := bilateral_read (windowIndex (Q := Q) (n := n) c) (windowIndex_injective hc hlen)
  have hread : MeasurePreserving (fun E : ExpSample => fun i : WindowLabels n Q => E (windowIndex c i)) bilateralExp (Measure.pi (fun _ : WindowLabels n Q => e)) := by
    simpa only [Measure.infinitePi_eq_pi] using read
  have hsplit := measurePreserving_sumPiEquivProdPi (X := fun _ : WindowLabels n Q => ℝ) (fun _ => e)
  have houter := measurePreserving_sumPiEquivProdPi (X := fun _ : Fin Q ⊕ Fin Q => ℝ) (fun _ => e)
  have hmarked := measurePreserving_sumPiEquivProdPi (X := fun _ : MarkedLabels n => ℝ) (fun _ => e)
  have hcurry : MeasurePreserving (MeasurableEquiv.piCurry (fun (i : Fin k) (_ : Fin (n i)) => ℝ))
      (Measure.pi (fun _ : Σ i, Fin (n i) => e)) (Measure.pi (fun i : Fin k => iidExp (n i))) := by
    refine ⟨(MeasurableEquiv.piCurry _).measurable, ?_⟩
    simpa only [Measure.infinitePi_eq_pi, iidExp] using
      Measure.infinitePi_map_piCurry (fun (i : Fin k) (_ : Fin (n i)) => e)
  unfold markedInput
  exact (houter.prod ((hcurry.prod (MeasurePreserving.id _)).comp hmarked)).comp (hsplit.comp hread)

noncomputable def windowBase (δ : ℝ) (Q : ℕ) : ℝ≥0∞ :=
  ∫⁻ u : Chart Q × Chart Q, ENNReal.ofReal (Real.exp
    (-(δ + exteriorOffset δ u.1 + exteriorOffset δ u.2))) ∂(iidExp Q).prod (iidExp Q)

def windowHullWord (δ : ℝ) (c : ℕ → ℤ) (k Q : ℕ) : Set ExpSample :=
  {E | HullWord (bilateralPath δ E) (wordWindow c k Q) c k}

theorem windowWord_probability {k : ℕ} (n : Fin k → ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    {c : ℕ → ℤ} (hc : StrictMono c)
    (hlen : ∀ i : Fin k, c (i.val + 1) = c i.val + (n i : ℤ) + 1) (Q : ℕ) :
    bilateralExp (windowHullWord δ c k Q) = windowBase δ Q * ∏ i, borelMass δ (n i) := by
  classical
  let Out := Chart Q × Chart Q
  let a (u : Out) := exteriorOffset δ u.1
  let b (u : Out) := exteriorOffset δ u.2
  let T : Set (Out × (MarkedBlocks n × Chart (k + 1))) := {x | x.2 ∈ markedEvent n δ (a x.1) (b x.1)}
  have ha : Measurable a := (measurable_exteriorOffset δ).comp measurable_fst
  have hb : Measurable b := (measurable_exteriorOffset δ).comp measurable_snd
  have hT : MeasurableSet T := by
    change MeasurableSet {x : Out × (MarkedBlocks n × Chart (k + 1)) | (∀ i, x.2.1 i ∈ residualPolytope (n i) δ) ∧
      ∀ i, markedThreshold δ (a x.1) (b x.1) x.2.1 i ≤ x.2.2 i}
    simp only [Set.ofPred_and, Set.ofPred_forall]
    apply MeasurableSet.inter
    · exact MeasurableSet.iInter fun i => (measurableSet_residualPolytope _ _).preimage (by fun_prop)
    · exact MeasurableSet.iInter fun i => measurableSet_le
        (measurable_markedThreshold (ha.comp measurable_fst) (hb.comp measurable_fst)
          (measurable_fst.comp measurable_snd) δ i) (by fun_prop)
  have hAE : windowHullWord δ c k Q =ᵐ[bilateralExp] (windowRead n c Q) ⁻¹' T := by
    filter_upwards [bilateralExp_ae_nonnegative] with E hE
    apply propext
    exact window_hullWord_iff (bilateral_integrated δ E) hE hc n hlen Q
  let : IsProbabilityMeasure (markedInput n) := by unfold markedInput; infer_instance
  rw [measure_congr hAE, (windowRead_measurePreserving n hc hlen Q).measure_preimage hT.nullMeasurableSet,
    Measure.prod_apply hT]
  have hs (u : Out) :
      markedInput n (Prod.mk u ⁻¹' T) =
        ENNReal.ofReal (Real.exp (-(δ + a u + b u))) * ∏ i, borelMass δ (n i) :=
    marked_probability n hδ (exteriorOffset_nonneg δ u.1) (exteriorOffset_nonneg δ u.2)
  simp_rw [hs]
  rw [lintegral_mul_const _ (by fun_prop)]
  rfl

end BorelRenewal
