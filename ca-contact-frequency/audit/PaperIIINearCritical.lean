import audit.PaperIIIStatistics
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! The transition-rooted weak limit of §9. Spreading each mass across
its mesh interval lets Fatou's lemma give the open-set lower limit. -/
open BorelRenewal Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
namespace PaperIII
noncomputable section

attribute [local instance] Classical.propDecidable

private theorem transitionBorelReal_nonneg {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) :
    0 ≤ transitionBorelReal ε n :=
  mul_nonneg hε (mul_nonneg (borelReal_nonneg ..) (Nat.cast_nonneg _))

private theorem transitionBorelReal_summable {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    Summable (transitionBorelReal ε) := by
  have H := ENNReal.summable_toReal (f := fun n : ℕ => ((n+1 : ℕ) : ℝ≥0∞)*borelMass (1-ε) n)
    (by rw [borelMass_mean (sub_pos.mpr hε') (by linarith : 1-ε < 1)]; exact ENNReal.ofReal_ne_top)
  apply Summable.mul_left
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_natCast,borelReal,mul_comm] using H

private def transitionStep (ε : ℝ) (n : ℕ) : ℝ :=
  ε^2*((n+1 : ℕ) : ℝ)

private def transitionMeasure (ε : ℝ) : Measure ℝ :=
  Measure.sum (fun n => ENNReal.ofReal (transitionBorelReal ε n) • Measure.dirac (transitionStep ε n))

private theorem transitionMeasure_apply (ε : ℝ) {G : Set ℝ} (hG : MeasurableSet G) :
    transitionMeasure ε G =
      ∑' n, if transitionStep ε n ∈ G then ENNReal.ofReal (transitionBorelReal ε n) else 0 := by
  classical
  rw [transitionMeasure,Measure.sum_apply _ hG]
  refine tsum_congr fun n => ?_
  rw [Measure.smul_apply,Measure.dirac_apply' _ hG]
  by_cases h : transitionStep ε n ∈ G <;> simp [h]

private theorem isProbabilityMeasure_transitionMeasure {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    IsProbabilityMeasure (transitionMeasure ε) := by
  constructor
  rw [transitionMeasure_apply ε MeasurableSet.univ]
  simp only [mem_univ,ite_true]
  rw [← ENNReal.ofReal_tsum_of_nonneg (transitionBorelReal_nonneg hε.le)
    (transitionBorelReal_summable hε hε'),transitionBorelReal_normalized hε hε',ENNReal.ofReal_one]

/-- The probability law of ε² times the transition-rooted Borel
face length. The default outside the subcritical parameter interval is
irrelevant to the right-hand limit at zero. -/
def transitionBorelLaw (ε : ℝ) : ProbabilityMeasure ℝ :=
  if h : 0 < ε ∧ ε < 1 then ⟨transitionMeasure ε,isProbabilityMeasure_transitionMeasure h.1 h.2⟩
  else ⟨Measure.dirac 0,Measure.dirac.isProbabilityMeasure⟩

theorem transitionBorelLaw_apply {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    {G : Set ℝ} (hG : MeasurableSet G) :
    (transitionBorelLaw ε : Measure ℝ) G =
      ∑' n, if ε^2*((n+1 : ℕ) : ℝ) ∈ G then ENNReal.ofReal (transitionBorelReal ε n) else 0 := by
  have hlaw : transitionBorelLaw ε =
      (⟨transitionMeasure ε,isProbabilityMeasure_transitionMeasure hε hε'⟩ : ProbabilityMeasure ℝ) := by
    unfold transitionBorelLaw ProbabilityMeasure
    exact dite_eq_left ⟨hε,hε'⟩
  rw [hlaw]
  exact transitionMeasure_apply ε hG

/-- Chi squared with one degree of freedom, i.e. Gamma with shape and
rate both one half. -/
def chiSquaredOneLaw : ProbabilityMeasure ℝ :=
  ⟨gammaMeasure (1/2) (1/2),isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)⟩

private theorem chiSquared_gammaPDF {x : ℝ} (hx : 0 < x) :
    gammaPDF (1/2) (1/2) x = ENNReal.ofReal (Real.exp (-x/2)/Real.sqrt (2*Real.pi*x)) := by
  rw [gammaPDF_of_nonneg hx.le,Real.Gamma_one_half_eq,show (1/2 : ℝ)-1 = -(1/2) by norm_num,
    Real.rpow_neg hx.le,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow]
  congr 1
  rw [show -(1/2*x) = -x/2 by ring,Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1),
    Real.sqrt_one]
  field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne',
    (Real.sqrt_pos.mpr Real.pi_pos).ne',(Real.sqrt_pos.mpr hx).ne']

private def meshCell (ε : ℝ) (n : ℕ) : Set ℝ :=
  Ico (ε^2*(n : ℝ)) (transitionStep ε n)

private def meshDensity (ε : ℝ) (G : Set ℝ) (x : ℝ) : ℝ≥0∞ := by
  classical
  exact ∑' n : ℕ, (meshCell ε n).indicator
    (fun _ => if transitionStep ε n ∈ G then ENNReal.ofReal (transitionBorelReal ε n/ε^2) else 0) x

private theorem measurable_meshDensity (ε : ℝ) (G : Set ℝ) : Measurable (meshDensity ε G) := by
  classical
  apply Measurable.tsum
  intro n
  exact measurable_const.indicator measurableSet_Ico

private theorem meshCell_volume (ε : ℝ) (n : ℕ) :
    volume (meshCell ε n) = ENNReal.ofReal (ε^2) := by
  rw [meshCell,Real.volume_Ico,transitionStep,Nat.cast_succ,show ε^2*((n : ℝ)+1)-ε^2*n = ε^2 by ring]

private theorem lintegral_meshDensity {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1)
    {G : Set ℝ} (hG : MeasurableSet G) :
    ∫⁻ x, meshDensity ε G x = (transitionBorelLaw ε : Measure ℝ) G := by
  classical
  simp only [meshDensity]
  rw [transitionBorelLaw_apply hε hε' hG,lintegral_tsum]
  · refine tsum_congr fun n => ?_
    have hcell : MeasurableSet (meshCell ε n) := measurableSet_Ico
    rw [lintegral_indicator_const hcell,meshCell_volume]
    change _ = if transitionStep ε n ∈ G then ENNReal.ofReal (transitionBorelReal ε n) else 0
    by_cases h : transitionStep ε n ∈ G
    · simp only [h,ite_true]
      rw [← ENNReal.ofReal_mul (div_nonneg (transitionBorelReal_nonneg hε.le n) (sq_nonneg _)),
        div_mul_cancel₀ _ (pow_pos hε 2).ne']
    · rw [ite_eq_right h,ite_eq_right h,zero_mul]
  · intro n
    exact (measurable_const.indicator measurableSet_Ico).aemeasurable

private theorem meshCell_iff_floor {ε x : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) (n : ℕ) :
    x ∈ meshCell ε n ↔ n = ⌊x/ε^2⌋₊ := by
  have hp := pow_pos hε 2
  rw [meshCell,mem_Ico,transitionStep]
  constructor
  · intro h
    apply le_antisymm
    · exact (Nat.le_floor_iff (div_nonneg hx hp.le)).mpr
        ((le_div_iff₀ hp).mpr (by simpa only [mul_comm] using h.1))
    · have hlt : x/ε^2 < ((n+1 : ℕ) : ℝ) :=
        (div_lt_iff₀ hp).mpr (by simpa only [mul_comm] using h.2)
      exact Nat.lt_succ_iff.mp ((Nat.floor_lt (div_nonneg hx hp.le)).mpr hlt)
  · rintro rfl
    exact ⟨by
      have H := (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg hx hp.le))
      simpa only [mul_comm] using H,
      by
        have H := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one (x/ε^2))
        simpa only [Nat.cast_succ,mul_comm] using H⟩

private theorem meshStep_tendsto {x : ℝ} (hx : 0 < x) :
    Tendsto (fun ε => transitionStep ε ⌊x/ε^2⌋₊) (𝓝[>] 0) (𝓝 x) := by
  have H := (tendsto_id.mono_right nhdsWithin_le_nhds : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0)).pow 2
  have H' := H.const_add x
  simp only [zero_pow (by decide : 2 ≠ 0),add_zero] at H'
  refine tendsto_const_nhds.squeeze' H' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact ((meshCell_iff_floor (show 0 < ε from hε) hx.le _).mpr rfl).2.le
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hc := ((meshCell_iff_floor (show 0 < ε from hε) hx.le _).mpr rfl).1
    unfold transitionStep
    rw [Nat.cast_succ,mul_add,mul_one]
    exact add_le_add hc le_rfl

private theorem meshDensity_eventually_eq {x : ℝ} (hx : 0 < x) {G : Set ℝ} (hG : IsOpen G) (hxG : x ∈ G) :
    (fun ε => meshDensity ε G x) =ᶠ[𝓝[>] 0]
      (fun ε => ENNReal.ofReal (transitionBorelReal ε ⌊x/ε^2⌋₊/ε^2)) := by
  classical
  have ht := meshStep_tendsto hx
  filter_upwards [self_mem_nhdsWithin,ht.eventually (hG.mem_nhds hxG)] with ε hε hG'
  let n := ⌊x/ε^2⌋₊
  unfold meshDensity
  rw [tsum_eq_single n]
  · rw [indicator_of_mem ((meshCell_iff_floor (show 0 < ε from hε) hx.le _).mpr rfl),
      ite_eq_left (show transitionStep ε n ∈ G from hG')]
  · exact fun m hm => indicator_of_notMem
      (fun h => hm ((meshCell_iff_floor (show 0 < ε from hε) hx.le _).mp h)) _

private theorem meshDensity_tendsto_gamma {x : ℝ} (hx : 0 < x)
    {G : Set ℝ} (hG : IsOpen G) (hxG : x ∈ G) :
    Tendsto (fun ε => meshDensity ε G x) (𝓝[>] 0) (𝓝 (gammaPDF (1/2) (1/2) x)) := by
  have hzero : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := tendsto_id.mono_right nhdsWithin_le_nhds
  have hpow : Tendsto (fun ε : ℝ => ε^2) (𝓝[>] 0) (𝓝 0) := by simpa using hzero.pow 2
  have hpos : Tendsto (fun ε : ℝ => ε^2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hpow,?_⟩
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact pow_pos (show 0 < ε from hε) _
  have hn : Tendsto (fun ε : ℝ => ⌊x/ε^2⌋₊) (𝓝[>] 0) atTop :=
    tendsto_nat_floor_atTop.comp (by simpa only [div_eq_mul_inv,Pi.inv_apply] using
      hpos.inv_tendsto_nhdsGT_zero.const_mul_atTop hx)
  have htarget := meshStep_tendsto hx
  have H := transition_borel_local_limit (tendsto_id (x := 𝓝[>] (0 : ℝ))) hn hx htarget
  rw [chiSquared_gammaPDF hx]
  exact ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp H).congr'
    (meshDensity_eventually_eq hx hG hxG).symm)

/-- Section 9's transition-rooted χ² limit. The inequality for each
open set is Fatou's lemma on the weighted mesh intervals. -/
theorem transition_borel_chiSquaredOne :
    Tendsto transitionBorelLaw (𝓝[>] 0) (𝓝 chiSquaredOneLaw) := by
  classical
  apply tendsto_of_forall_isOpen_le_liminf'
  intro G hG
  rw [show (chiSquaredOneLaw : Measure ℝ) G = (gammaMeasure (1/2) (1/2)) G from rfl,
    gammaMeasure,withDensity_apply _ hG.measurableSet,← lintegral_indicator hG.measurableSet]
  calc
    _ ≤ ∫⁻ x, liminf (fun ε => meshDensity ε G x) (𝓝[>] 0) := by
      apply lintegral_mono
      intro x
      by_cases hxG : x ∈ G
      · rw [indicator_of_mem hxG]
        rcases lt_trichotomy x 0 with hx | rfl | hx
        · rw [gammaPDF_of_neg hx]; exact zero_le
        · rw [gammaPDF_of_nonneg le_rfl]
          simpa only [Real.zero_rpow (by norm_num : (1/2 : ℝ)-1 ≠ 0),mul_zero,zero_mul,ENNReal.ofReal_zero]
            using (zero_le : (0 : ℝ≥0∞) ≤ liminf (fun ε => meshDensity ε G 0) (𝓝[>] 0))
        · exact le_of_eq (meshDensity_tendsto_gamma hx hG hxG).liminf_eq.symm
      · rw [indicator_of_notMem hxG]; exact zero_le
    _ ≤ liminf (fun ε => ∫⁻ x, meshDensity ε G x) (𝓝[>] 0) :=
      lintegral_liminf_le (fun ε => measurable_meshDensity ε G)
    _ = _ := by
      refine liminf_congr ?_
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with ε hε hε'
      exact lintegral_meshDensity (show 0 < ε from hε) hε' hG.measurableSet

end
end PaperIII

#check PaperIII.transitionBorelLaw_apply
#print axioms PaperIII.transitionBorelLaw_apply
#print PaperIII.chiSquaredOneLaw
#print axioms PaperIII.chiSquaredOneLaw
#check PaperIII.transition_borel_chiSquaredOne
#print axioms PaperIII.transition_borel_chiSquaredOne
