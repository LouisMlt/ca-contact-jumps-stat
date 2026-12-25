import PaperIII.WindowModel
import PaperIII.FamilyFaces
import audit.FixedWindowPG
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-! Paper III §§5 and 7 share the Paper II bilateral model. The survival
probability includes the first increment, so a chart of length Q corresponds
to manuscript radius and survival time Q+1. -/
open BorelRenewal CAFrequency Filter MeasureTheory ProbabilityTheory Set
open scoped Asymptotics ENNReal Topology
namespace PaperIII
noncomputable section

/-- The area through time t for increments e-δ followed by uⱼ-δ.
Its first slope is e-δ and subsequent slopes subtract finiteSlope δ u. -/
def integratedSurvivalArea {Q : ℕ} (δ e : ℝ) (u : Chart Q) (t : ℕ) : ℝ :=
  (t : ℝ)*(e-δ)-finitePath δ u t

theorem integratedSurvivalArea_succ {Q : ℕ} (δ e : ℝ) (u : Chart Q) (t : ℕ) :
    integratedSurvivalArea δ e u (t+1) =
      integratedSurvivalArea δ e u t+(e-δ-finiteSlope δ u t) := by
  simp only [integratedSurvivalArea,finitePath,Nat.cast_succ]
  ring

def survivalEvent (δ : ℝ) (Q : ℕ) : Set (ℝ × Chart Q) :=
  {p | ∀ t : ℕ, 0 < t → t ≤ Q+1 → 0 ≤ integratedSurvivalArea δ p.1 p.2 t}

def survivalProbability (δ : ℝ) (Q : ℕ) : ℝ :=
  (((expMeasure 1).prod (iidExp Q)) (survivalEvent δ Q)).toReal

theorem survivalEvent_eq_exterior (δ : ℝ) (Q : ℕ) :
    survivalEvent δ Q = {p | δ+exteriorOffset δ p.2 ≤ p.1} := by
  ext p
  change (∀ t : ℕ, 0 < t → t ≤ Q+1 → 0 ≤ integratedSurvivalArea δ p.1 p.2 t) ↔
    δ+exteriorOffset δ p.2 ≤ p.1
  simp only [integratedSurvivalArea,sub_nonneg,← exteriorOffset_le_iff]
  constructor <;> intro H <;> linarith only [H]

theorem windowModelContactFrequency_eq (δ : ℝ) (hδ : 0 ≤ δ) (Q : ℕ) :
    windowModelContactFrequency δ Q = (windowBase δ Q).toReal := by
  unfold windowModelContactFrequency windowModelMarginLaw
  rw [unitWidthWindowMargin_map_eq_modelSignedMarginLaw,measureReal_def,
    modelSignedMarginLaw_apply measurableSet_Ici]
  change (bilateralExp {E | 0 ≤ localSignedMargin δ Q (Q+1) E}).toReal = _
  rw [localSignedMargin_tail hδ le_rfl,neg_zero,Real.exp_zero,ENNReal.ofReal_one,mul_one]

private theorem survival_measure_eq (δ : ℝ) (hδ : 0 ≤ δ) (Q : ℕ) :
    ((expMeasure 1).prod (iidExp Q)) (survivalEvent δ Q) =
      ∫⁻ u : Chart Q, ENNReal.ofReal (Real.exp (-(δ+exteriorOffset δ u))) ∂iidExp Q := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [survivalEvent_eq_exterior,Measure.prod_apply_symm]
  · congr 1
    funext u
    change expMeasure 1 (Ici (δ+exteriorOffset δ u)) = _
    exact expMeasure_one_Ici (add_nonneg hδ (exteriorOffset_nonneg δ u))
  · exact measurableSet_le (by fun_prop) measurable_fst

private theorem windowBase_eq_exp_mul_survival_sq (δ : ℝ) (hδ : 0 ≤ δ) (Q : ℕ) :
    windowBase δ Q = ENNReal.ofReal (Real.exp δ) *
      (((expMeasure 1).prod (iidExp Q)) (survivalEvent δ Q))^2 := by
  let v (u : Chart Q) := ENNReal.ofReal (Real.exp (-(δ+exteriorOffset δ u)))
  have hv : Measurable v := by fun_prop
  rw [survival_measure_eq δ hδ Q,pow_two]
  change windowBase δ Q = _
  rw [← lintegral_prod_mul hv.aemeasurable hv.aemeasurable, ← lintegral_const_mul _ (by fun_prop)]
  unfold windowBase
  congr 1
  funext u
  dsimp only [v]
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add,
    ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2
  ring

/-- Proposition 1, exact factorization at every radius and δ≥0. -/
theorem window_contact_eq_exp_mul_survival_sq (δ : ℝ) (hδ : 0 ≤ δ) (Q : ℕ) :
    windowModelContactFrequency δ Q = Real.exp δ * (survivalProbability δ Q)^2 := by
  rw [windowModelContactFrequency_eq δ hδ,windowBase_eq_exp_mul_survival_sq δ hδ Q,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_nonneg _),pow_two,ENNReal.toReal_mul,
    survivalProbability,pow_two]

/-- Vysotsky, Positivity of integrated random walks (2014), Theorem 1,
for centered exponential increments of variance one. -/
def VysotskyCriticalPersistence : Prop :=
  ∃ C : ℝ, 0 < C ∧ survivalProbability 1 ~[atTop]
    fun Q => C*((Q+1 : ℕ) : ℝ)^(-(1/4) : ℝ)

theorem critical_window_contact_equivalent (h : VysotskyCriticalPersistence) :
    ∃ C : ℝ, 0 < C ∧ windowModelContactFrequency 1 ~[atTop]
      fun Q => Real.exp 1*C^2*((Q+1 : ℕ) : ℝ)^(-(1/2) : ℝ) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  have H := (Asymptotics.IsEquivalent.refl (u := fun _ : ℕ => Real.exp 1)).mul (h.pow 2)
  refine (H.congr_left (Eventually.of_forall fun Q => ?_)).congr_right (Eventually.of_forall fun Q => ?_)
  · exact (window_contact_eq_exp_mul_survival_sq 1 zero_le_one Q).symm
  · change Real.exp 1*(C*((Q+1 : ℕ) : ℝ)^(-(1/4) : ℝ))^2 =
      Real.exp 1*C^2*((Q+1 : ℕ) : ℝ)^(-(1/2) : ℝ)
    rw [mul_pow,pow_two (((Q+1 : ℕ) : ℝ)^(-(1/4) : ℝ)),← Real.rpow_add (by positivity)]
    rw [show -(1/4 : ℝ)+ -(1/4) = -(1/2) by norm_num, mul_assoc]

private theorem finiteSlope_mono_drift {δ η : ℝ} (h : δ ≤ η) {Q : ℕ} (u : Chart Q) (t : ℕ) :
    finiteSlope δ u t ≤ finiteSlope η u t := by
  induction t with
  | zero => rfl
  | succ t ih => exact sub_le_sub_right (add_le_add ih h) _

private theorem exteriorOffset_mono_drift {δ η : ℝ} (h : δ ≤ η) {Q : ℕ} (u : Chart Q) :
    exteriorOffset δ u ≤ exteriorOffset η u := by
  have H (t : ℕ) : finitePath δ u t ≤ finitePath η u t := by
    induction t with
    | zero => rfl
    | succ t ih => exact add_le_add ih (finiteSlope_mono_drift h u t)
  refine (exteriorOffset_le_iff _ _ _).mpr fun t ht hQ => (H t).trans ?_
  exact (exteriorOffset_le_iff _ _ _).mp le_rfl t ht hQ

theorem windowModelContactFrequency_antitone {δ η : ℝ} (hδ : 0 ≤ δ) (h : δ ≤ η) (Q : ℕ) :
    windowModelContactFrequency η Q ≤ windowModelContactFrequency δ Q := by
  rw [windowModelContactFrequency_eq _ (hδ.trans h),windowModelContactFrequency_eq _ hδ]
  apply ENNReal.toReal_mono
  · have hh := localSignedMargin_tail hδ (show (0 : ℝ) ≤ 0 from le_rfl) Q 0
    rw [neg_zero,Real.exp_zero,ENNReal.ofReal_one,mul_one] at hh
    rw [← hh]
    exact measure_ne_top _ _
  · unfold windowBase
    apply lintegral_mono
    intro u
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg
      (add_le_add (add_le_add h (exteriorOffset_mono_drift h u.1)) (exteriorOffset_mono_drift h u.2))))

/-- Critical and supercritical extinction follows from Paper II's
subcritical limit and monotonicity in the drift. -/
theorem window_model_contact_extinction {κ : ℝ} (hκ : 1 ≤ κ) :
    Tendsto (windowModelContactFrequency κ) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let η := min (ε/2) (1/2)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  let δ := 1-η
  have hδ : 0 < δ := by have H := min_le_right (ε/2) (1/2 : ℝ); dsimp [δ,η]; linarith only [H]
  have hδ' : δ < 1 := by dsimp [δ]; linarith only [hη]
  have H := windowBase_tendsto δ hδ.le 0
  rw [contact_probability_eq hδ hδ'] at H
  have HT := (ENNReal.continuousAt_toReal ENNReal.ofReal_ne_top).tendsto.comp H
  have HT' : Tendsto (windowModelContactFrequency δ) atTop (𝓝 (1-δ)) := by
    rw [← ENNReal.toReal_ofReal (sub_nonneg.mpr hδ'.le)]
    exact HT.congr (fun Q => (windowModelContactFrequency_eq δ hδ.le Q).symm)
  have hl : 1-δ < ε := by
    have H := min_le_left (ε/2) (1/2 : ℝ)
    dsimp [δ,η]
    linarith only [H,hε]
  filter_upwards [HT'.eventually (Iio_mem_nhds hl)] with Q hQ
  have hnonneg : 0 ≤ windowModelContactFrequency κ Q := ENNReal.toReal_nonneg
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hnonneg]
  exact (windowModelContactFrequency_antitone hδ.le (hδ'.le.trans hκ) Q).trans_lt hQ

theorem ca_density_zero_of_PG {a : ℕ → ℕ} {z : ℕ → ℝ} {γ κ : ℝ} {k B : ℕ} {f : ℝ → ℝ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hB : ClassicalCAMaxMultiplicityBound B)
    (hpnt : PrimeRankAsymptotic) (hPG : PrimeGapProductHypothesis) (hk : 0 < k)
    (hf : Regular f) (hc : Tendsto (curvature f) atTop (𝓝 κ)) (hκ : 1 ≤ κ)
    {p : ℕ → Prop} (hp : ∀ i, p i → contact (abscissa f a) (caY k a) i) :
    Tendsto (prefixMean (CAFrequency.indicator p)) atTop (𝓝 0) :=
  density_zero_of_window_limits (abscissa_strict ha hf) (caY_strictMono ha hk)
    (fun R => ca_window_contact_frequency_of_PG R ha hz hsc hB hpnt hPG hk hf hc)
    (window_model_contact_extinction hκ) hp

theorem ca_completed_faces_of_PG {a : ℕ → ℕ} {z : ℕ → ℝ} {γ κ : ℝ} {k B : ℕ}
    {f : ℝ → ℝ} {p : ℕ → Prop} (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hB : ClassicalCAMaxMultiplicityBound B)
    (hpnt : PrimeRankAsymptotic) (hPG : PrimeGapProductHypothesis) (hk : 0 < k)
    (hf : Regular f) (hc : Tendsto (curvature f) atTop (𝓝 κ)) (hκ : 1 ≤ κ)
    (hp : ∀ i, p i → contact (abscissa f a) (caY k a) i) (hcof : ∀ N, ∃ i > N, p i) :
    LateCompletedFaceLimits a p :=
  completed_faces_of_cofinal_contacts ha hz hB hsc hk hf (zero_lt_one.trans_le hκ) hc hp hcof
    (ca_density_zero_of_PG ha hz hsc hB hpnt hPG hk hf hc hκ (fun _ h => h))

end
end PaperIII

#print PaperIII.integratedSurvivalArea
#print axioms PaperIII.integratedSurvivalArea
#print PaperIII.survivalProbability
#print axioms PaperIII.survivalProbability
#check PaperIII.window_contact_eq_exp_mul_survival_sq
#print axioms PaperIII.window_contact_eq_exp_mul_survival_sq
#print PaperIII.VysotskyCriticalPersistence
#print axioms PaperIII.VysotskyCriticalPersistence
#check PaperIII.critical_window_contact_equivalent
#print axioms PaperIII.critical_window_contact_equivalent
#check PaperIII.windowModelContactFrequency_antitone
#print axioms PaperIII.windowModelContactFrequency_antitone
#check PaperIII.window_model_contact_extinction
#print axioms PaperIII.window_model_contact_extinction
#check PaperIII.ca_density_zero_of_PG
#print axioms PaperIII.ca_density_zero_of_PG
#check PaperIII.ca_completed_faces_of_PG
#print axioms PaperIII.ca_completed_faces_of_PG
