import PaperIII.FixedWindow
import CAFrequency.FiniteMarginStatistics
import Mathlib.MeasureTheory.Constructions.Pi

open Filter Set CAFrequency MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Topology
namespace PaperIII
noncomputable section

private theorem sup'_add_real {ι : Type*} (F : Finset ι) (hF : F.Nonempty) (a : ℝ) (f : ι → ℝ) :
    F.sup' hF (fun i => f i+a) = F.sup' hF f+a := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ (fun j hj => add_le_add_left (Finset.le_sup' f hj) _)
  · obtain ⟨j,hj,h⟩ := Finset.exists_mem_eq_sup' hF f
    rw [h]
    exact Finset.le_sup' (fun i => f i+a) hj

/-- Changing the middle gap changes the model margin by exactly the same
amount, with all other gaps fixed. -/
theorem unitWidthWindowMargin_centre_change (κ : ℝ) (R : ℕ)
    {g g' : Fin (localGapCount R) → ℝ}
    (h : ∀ j, j.val ≠ R → g' j = g j) :
    unitWidthWindowMargin κ R g' = unitWidthWindowMargin κ R g +
      (g' ⟨R,by unfold localGapCount; omega⟩ - g ⟨R,by unfold localGapCount; omega⟩) := by
  let c : Fin (localGapCount R) := ⟨R,by unfold localGapCount; omega⟩
  let D := g c-g' c
  let a (v : Fin (localGapCount R) → ℝ) (j : ℕ) :=
    ∑ d ∈ Finset.range j, (κ-if hd : d < localGapCount R then v ⟨d,hd⟩ else 0)
  have ha (j : ℕ) : a g' j = a g j + if R < j then D else 0 := by
    calc
      _ = ∑ d ∈ Finset.range j,
          ((κ-(if hd : d < localGapCount R then g ⟨d,hd⟩ else 0))+(if d = R then D else 0)) := by
        apply Finset.sum_congr rfl
        intro d _
        by_cases hd : d = R
        · subst d
          simp only [dite_eq_left c.isLt,ite_true,D,c]
          ring
        · by_cases ht : d < localGapCount R
          · simp only [dite_eq_left ht,ite_eq_right hd,add_zero,h ⟨d,ht⟩ hd]
          · simp only [dite_eq_right ht,ite_eq_right hd,add_zero]
      _ = _ := by
        simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_range,a]
  let L (v : Fin (localGapCount R) → ℝ) (j : Fin (R+1)) :=
    (∑ d ∈ Finset.range (R+1-j.val), a v (j.val+d))/(R+1-j.val : ℕ)
  let V (v : Fin (localGapCount R) → ℝ) (j : Fin (R+1)) :=
    (∑ d ∈ Finset.range (j.val+1), a v (R+1+d))/(j.val+1 : ℕ)
  have hL : L g' = L g := by
    funext j
    unfold L
    congr 1
    apply Finset.sum_congr rfl
    intro d hd
    rw [ha,ite_eq_right (by have := Finset.mem_range.mp hd; have := j.isLt; omega),add_zero]
  have hV : V g' = fun j => V g j+D := by
    funext j
    unfold V
    have hR (d : ℕ) : R < R+1+d := by omega
    simp only [ha,hR,ite_true]
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,add_div,
      mul_comm ((j.val+1 : ℕ) : ℝ),mul_div_cancel_right₀ _ (by positivity)]
  change Finset.univ.inf' Finset.univ_nonempty (L g') - Finset.univ.sup' Finset.univ_nonempty (V g') =
    Finset.univ.inf' Finset.univ_nonempty (L g) - Finset.univ.sup' Finset.univ_nonempty (V g)+(g' c-g c)
  rw [hL,hV,sup'_add_real]
  dsimp only [D]
  ring

def windowModelMarginLaw (κ : ℝ) (R : ℕ) : ProbabilityMeasure ℝ :=
  (exponentialGapProduct (localGapCount R)).map (unitWidthWindowMargin κ R)

theorem window_model_margin_atomless (κ : ℝ) (R : ℕ) (t : ℝ) :
    (windowModelMarginLaw κ R : Measure ℝ) {t} = 0 := by
  classical
  let μ := expMeasure 1
  let : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure zero_lt_one
  let c : Fin (2*R+1) := ⟨R,by omega⟩
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (2*R+1) => ℝ) c
  let U : (Fin (2*R+1) → ℝ) → ℝ := unitWidthWindowMargin κ R
  let S : Set (ℝ × (Fin (2*R) → ℝ)) := {p | U (e.symm p) = t}
  have hS : MeasurableSet S := measurableSet_eq_fun
    ((continuous_unitWidthWindowMargin κ R).measurable.comp e.symm.measurable) measurable_const
  have hpre : U ⁻¹' ({t} : Set ℝ) = e ⁻¹' S := by
    ext v
    change U v = t ↔ U (e.symm (e v)) = t
    rw [e.symm_apply_apply]
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (2*R+1) => μ) c
  have hμ (t : ℝ) : μ {t} = 0 := by
    unfold μ expMeasure gammaMeasure
    exact withDensity_absolutelyContinuous _ _ (measure_singleton t)
  have hsection (u : Fin (2*R) → ℝ) : (fun b => (b,u)) ⁻¹' S = {t-U (e.symm (0,u))} := by
    ext b
    have h₀ : ∀ j : Fin (2*R+1), j.val ≠ R → e.symm (b,u) j = e.symm (0,u) j := by
      intro j hj
      have hne : j ≠ c := fun h => hj (congrArg Fin.val h)
      obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hne
      change Fin.insertNth (α := fun _ => ℝ) c b u (c.succAbove l) =
        Fin.insertNth (α := fun _ => ℝ) c 0 u (c.succAbove l)
      simp
    have he := unitWidthWindowMargin_centre_change κ R h₀
    have hc (b : ℝ) : e.symm (b,u) c = b := by
      change Fin.insertNth (α := fun _ => ℝ) c b u c = b
      simp
    change U (e.symm (b,u)) = U (e.symm (0,u)) + (e.symm (b,u) c - e.symm (0,u) c) at he
    rw [hc b,hc 0,sub_zero] at he
    change U (e.symm (b,u)) = t ↔ b = t-U (e.symm (0,u))
    rw [he]
    exact eq_sub_iff_add_eq'.symm
  unfold windowModelMarginLaw exponentialGapProduct
  rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply
    (continuous_unitWidthWindowMargin κ R).measurable (measurableSet_singleton _)]
  change (Measure.pi (fun _ : Fin (2*R+1) => μ)) (U ⁻¹' {t}) = 0
  rw [hpre]
  have H : (Measure.pi (fun _ : Fin (2*R+1) => μ)) (e ⁻¹' S) =
      (μ.prod (Measure.pi (fun _ : Fin (2*R) => μ))) S := hmp.measure_preimage hS.nullMeasurableSet
  rw [H,Measure.prod_apply_symm hS]
  simp_rw [hsection,hμ,lintegral_zero]

def windowModelContactFrequency (κ : ℝ) (R : ℕ) : ℝ :=
  (windowModelMarginLaw κ R : Measure ℝ).real (Ici 0)

theorem ca_window_contact_frequency_of_PG {a : ℕ → ℕ} {z : ℕ → ℝ} {γ κ : ℝ} {k B : ℕ}
    {f : ℝ → ℝ} (R : ℕ) (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hB : ClassicalCAMaxMultiplicityBound B)
    (hpnt : PrimeRankAsymptotic) (hPG : PrimeGapProductHypothesis) (hk : 0 < k)
    (hf : Regular f) (hc : Tendsto (curvature f) atTop (𝓝 κ)) :
    Tendsto (prefixMean (CAFrequency.indicator (fun i =>
      0 ≤ windowSignedMargin (abscissa f a) (caY k a) R i))) atTop
      (𝓝 (windowModelContactFrequency κ R)) := by
  apply prefix_frequency_of_weak_empirical_limit
    (ca_window_margin_weak_of_PG R ha hz hsc hB hpnt hPG hk hf hc) measurableSet_Ici
  rw [frontier_Ici]
  exact window_model_margin_atomless κ R 0

/-- The window-majorant inequality applies to every prefix and every
radius. Incomplete initial windows use the available left indices. -/
theorem density_le_window {x y : ℕ → ℝ} (hx : StrictMono x) (hy : StrictMono y)
    (R n : ℕ) {p : ℕ → Prop} (hp : ∀ i, p i → contact x y i) :
    prefixMean (CAFrequency.indicator p) n ≤
      prefixMean (CAFrequency.indicator (fun i => 0 ≤ windowSignedMargin x y R i)) n := by
  apply prefixMean_mono
  intro i
  classical
  unfold CAFrequency.indicator
  split
  next hi =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (hp i hi).1)
    have h := localSignedSupportingMargin_nonneg_of_contact hx hy R j (hp _ hi).2
    unfold localSignedSupportingMargin at h
    have hcast : 0 < ((j+1 : ℕ) : ℝ) := by positivity
    have hj : 0 ≤ windowSignedMargin x y R (j+1) :=
      mul_nonneg (by positivity) (nonneg_of_mul_nonneg_right h hcast)
    simp only [hj,ite_true,le_refl]
  next _ => split <;> norm_num

/-- Local contact frequencies give global upper bounds. The limit in the
window radius is taken after the prefix limit at each fixed radius. -/
theorem density_zero_of_window_limits {x y : ℕ → ℝ} (hx : StrictMono x) (hy : StrictMono y)
    {d : ℕ → ℝ}
    (hlocal : ∀ R, Tendsto (prefixMean (CAFrequency.indicator (fun i =>
      0 ≤ windowSignedMargin x y R i))) atTop (𝓝 (d R)))
    (hd : Tendsto d atTop (𝓝 0)) {p : ℕ → Prop} (hp : ∀ i, p i → contact x y i) :
    Tendsto (prefixMean (CAFrequency.indicator p)) atTop (𝓝 0) := by
  have hlo (n : ℕ) : 0 ≤ prefixMean (CAFrequency.indicator p) n := by
    unfold prefixMean
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => by
      classical
      unfold CAFrequency.indicator
      split <;> norm_num)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨R,hR⟩ := (hd.eventually (Iio_mem_nhds (show (0 : ℝ) < ε from hε))).exists
  filter_upwards [(hlocal R).eventually (Iio_mem_nhds hR)] with n hn
  simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (hlo n)] using (density_le_window hx hy R n hp).trans_lt hn

end
end PaperIII
