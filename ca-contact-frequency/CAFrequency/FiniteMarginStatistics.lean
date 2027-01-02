module

public import CAFrequency.EmpiricalTransfer
public import CAFrequency.ThresholdGapMean
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace CAFrequency

noncomputable section

theorem prefix_frequency_of_weak_empirical_limit {Ω : Type*} [PseudoMetricSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [MeasurableSingletonClass Ω]
    {a : ℕ → Ω} {μ : ProbabilityMeasure Ω} (h : Tendsto (empiricalProbability a) atTop (𝓝 μ))
    {S : Set Ω} (hS : MeasurableSet S) (hnull : (μ : Measure Ω) (frontier S) = 0) :
    Tendsto (prefixMean (indicator (fun i => a i ∈ S))) atTop (𝓝 ((μ : Measure Ω).real S)) := by
  have hlim := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h hnull
  have ht := (ENNReal.continuousAt_toReal (measure_ne_top (μ : Measure Ω) S)).tendsto.comp hlim
  change Tendsto (fun n => (empiricalProbability a n : Measure Ω).real S) atTop
    (𝓝 ((μ : Measure Ω).real S)) at ht
  rw [← tendsto_add_atTop_iff_nat 1]
  simpa only [measureReal_empiricalProbability _ _ hS] using ht

/-- A Boolean contact pattern in a vector of signed margins. Zero counts
as a contact, consistently with the global supporting-line convention. -/
def signedMarginPattern {ι : Type*} (F : Finset ι) (bit : ι → Bool) : Set (ι → ℝ) :=
  {v | ∀ i ∈ F, 0 ≤ v i ↔ bit i = true}

def signedMarginSignSet (bit : Bool) : Set ℝ :=
  if bit then Ici 0 else Iio 0

private theorem signedMarginPattern_eq_iInter {ι : Type*} (F : Finset ι) (bit : ι → Bool) :
    signedMarginPattern F bit = ⋂ i ∈ F, (fun v => v i) ⁻¹' signedMarginSignSet (bit i) := by
  ext v
  simp only [signedMarginPattern, mem_ofPred_eq, mem_iInter, mem_preimage]
  exact forall_congr' fun i => forall_congr' fun _ => by cases bit i <;> simp [signedMarginSignSet, not_le]

theorem measurableSet_signedMarginPattern {ι : Type*} (F : Finset ι) (bit : ι → Bool) :
    MeasurableSet (signedMarginPattern F bit) := by
  rw [signedMarginPattern_eq_iInter]
  refine F.measurableSet_biInter fun i _ => (measurable_pi_apply i) ?_
  cases bit i
  · exact measurableSet_Iio
  · exact measurableSet_Ici

theorem signedMarginPattern_null_frontier {ι : Type*} (μ : Measure (ι → ℝ))
    (F : Finset ι) (bit : ι → Bool) (hnull : ∀ i ∈ F, μ {v | v i = 0} = 0) :
    μ (frontier (signedMarginPattern F bit)) = 0 := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [signedMarginPattern]
  | insert i F hi ih =>
    have hsplit : signedMarginPattern (insert i F) bit =
        (fun v => v i) ⁻¹' signedMarginSignSet (bit i) ∩ signedMarginPattern F bit := by
      simp only [signedMarginPattern_eq_iInter, Finset.set_biInter_insert]
    have hsingle : frontier ((fun v : ι → ℝ => v i) ⁻¹' signedMarginSignSet (bit i)) ⊆
        {v | v i = 0} := by
      refine ((continuous_apply i).frontier_preimage_subset _).trans ?_
      cases bit i <;> simp only [signedMarginSignSet, Bool.false_eq_true, ite_false,
        ite_true, frontier_Iio, frontier_Ici]
      all_goals exact fun _ h => h
    rw [hsplit]
    refine measure_mono_null ((frontier_inter_subset _ _).trans
      (union_subset_union inter_subset_left inter_subset_right)) (measure_union_null
      (measure_mono_null hsingle (hnull i (Finset.mem_insert_self _ _)))
      (ih fun j hj => hnull j (Finset.mem_insert_of_mem hj)))

theorem signedMarginPattern_frequency_of_weak_empirical_limit {ι : Type*} [Fintype ι]
    {a : ℕ → ι → ℝ} {μ : ProbabilityMeasure (ι → ℝ)}
    (h : Tendsto (empiricalProbability a) atTop (𝓝 μ)) (F : Finset ι) (bit : ι → Bool)
    (hnull : ∀ i ∈ F, (μ : Measure (ι → ℝ)) {v | v i = 0} = 0) :
    Tendsto (prefixMean (indicator (fun j => ∀ i ∈ F, 0 ≤ a j i ↔ bit i = true))) atTop
      (𝓝 ((μ : Measure (ι → ℝ)).real (signedMarginPattern F bit))) :=
  prefix_frequency_of_weak_empirical_limit h (measurableSet_signedMarginPattern F bit)
    (signedMarginPattern_null_frontier _ F bit hnull)

theorem signedMarginBand_frequency_of_weak_empirical_limit {a : ℕ → ℝ}
    {μ : ProbabilityMeasure ℝ} (h : Tendsto (empiricalProbability a) atTop (𝓝 μ))
    {η : ℝ} (hη : 0 ≤ η) (h0 : (μ : Measure ℝ) {0} = 0) (h1 : (μ : Measure ℝ) {η} = 0) :
    Tendsto (prefixMean (indicator (fun j => 0 ≤ a j ∧ a j ≤ η))) atTop
      (𝓝 ((μ : Measure ℝ).real (Icc 0 η))) := by
  apply prefix_frequency_of_weak_empirical_limit h measurableSet_Icc
  rw [frontier_Icc hη, show ({0, η} : Set ℝ) = {0} ∪ {η} by ext; simp [or_comm]]
  exact measure_union_null h0 h1

def clamp (K : ℝ) (x : ℝ) : ℝ := min (max x 0) K

private theorem continuous_clamp (K : ℝ) : Continuous (clamp K) :=
  (continuous_id.max continuous_const).min continuous_const

private theorem prefixMean_clamp_of_weak_empirical_limit {f : ℕ → ℝ}
    {μ : ProbabilityMeasure ℝ} (h : Tendsto (empiricalProbability f) atTop (𝓝 μ))
    (K : ℝ) (hK : 0 ≤ K) : Tendsto (prefixMean (clamp K ∘ f)) atTop
      (𝓝 (∫ x, clamp K x ∂(μ : Measure ℝ))) := by
  let φ := BoundedContinuousFunction.ofNormedAddCommGroup (clamp K) (continuous_clamp K) K
    (fun x => by
      rw [Real.norm_eq_abs, clamp, abs_of_nonneg (le_min (le_max_right _ _) hK)]
      exact min_le_right _ _)
  have ht := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h φ
  simp only [integral_empiricalProbability] at ht
  rwa [← tendsto_add_atTop_iff_nat 1]

private theorem integrals_clamp_tendsto (μ : Measure ℝ) (hn : ∀ᵐ x ∂μ, 0 ≤ x)
    (hi : Integrable id μ) :
    Tendsto (fun n : ℕ => ∫ x, clamp n x ∂μ) atTop (𝓝 (∫ x, x ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence id
    (fun n => (continuous_clamp n).aestronglyMeasurable) hi ?_ ?_
  · intro n
    filter_upwards [hn] with x hx
    rw [clamp, max_eq_left hx, Real.norm_eq_abs, abs_of_nonneg (le_min hx (Nat.cast_nonneg _))]
    exact min_le_left _ _
  · filter_upwards [hn] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop x] with n hn
    simp [clamp, max_eq_left hx, min_eq_left hn]

/-- Nonnegative observables have convergent empirical means when dominated
eventually by observables whose distributions and first moments converge. -/
theorem prefixMean_of_weak_empirical_limit_of_dominated {f g : ℕ → ℝ}
    {μ ν : ProbabilityMeasure ℝ}
    (hf : Tendsto (empiricalProbability f) atTop (𝓝 μ))
    (hg : Tendsto (empiricalProbability g) atTop (𝓝 ν))
    (hfn : ∀ i, 0 ≤ f i) (hgn : ∀ i, 0 ≤ g i) (hfg : ∀ᶠ i in atTop, f i ≤ g i)
    (hμn : ∀ᵐ x ∂(μ : Measure ℝ), 0 ≤ x) (hνn : ∀ᵐ x ∂(ν : Measure ℝ), 0 ≤ x)
    (hμi : Integrable id (μ : Measure ℝ)) (hνi : Integrable id (ν : Measure ℝ))
    (hgm : Tendsto (prefixMean g) atTop (𝓝 (∫ x, x ∂(ν : Measure ℝ)))) :
    Tendsto (prefixMean f) atTop (𝓝 (∫ x, x ∂(μ : Measure ℝ))) := by
  let fm : ℝ := ∫ x, x ∂(μ : Measure ℝ)
  let gm : ℝ := ∫ x, x ∂(ν : Measure ℝ)
  have hμ := integrals_clamp_tendsto (μ : Measure ℝ) hμn hμi
  have hν := integrals_clamp_tendsto (ν : Measure ℝ) hνn hνi
  apply Metric.tendsto_atTop.2
  intro ε hε
  have hε8 : 0 < ε / 8 := by positivity
  have hball := Metric.ball_mem_nhds fm hε8
  have hball' := Metric.ball_mem_nhds gm hε8
  obtain ⟨K, hKμ, hKν⟩ := ((hμ.eventually hball).and (hν.eventually hball')).exists
  have hk : 0 ≤ (K : ℝ) := Nat.cast_nonneg _
  have hfK := prefixMean_clamp_of_weak_empirical_limit hf K hk
  have hgK := prefixMean_clamp_of_weak_empirical_limit hg K hk
  have hadd := eventually_prefixMean_le_of_eventually_le
    (f := fun i => f i - clamp K (f i)) (g := fun i => g i - clamp K (g i))
    (hfg.mono fun i hi => by
      simp only [clamp, max_eq_left (hfn i), max_eq_left (hgn i)]
      have hxy (x : ℝ) : x - min x K = max 0 (x - K) := by
        by_cases h : x ≤ K
        · rw [min_eq_left h, sub_self, max_eq_left (sub_nonpos.mpr h)]
        · rw [min_eq_right (le_of_not_ge h), max_eq_right (sub_nonneg.mpr (le_of_not_ge h))]
      rw [hxy, hxy]
      exact max_le_max le_rfl (sub_le_sub_right hi _)) hε8
  have hlower (N : ℕ) : prefixMean (clamp K ∘ f) N ≤ prefixMean f N :=
    prefixMean_mono (fun i => (min_le_left (max (f i) 0) _).trans_eq (max_eq_left (hfn i))) N
  rw [← eventually_atTop]
  filter_upwards [hfK.eventually (Metric.ball_mem_nhds _ hε8),
    (hgm.sub hgK).eventually (Metric.ball_mem_nhds _ hε8), hadd] with N hfN hgN hN
  rw [prefixMean_sub, prefixMean_sub] at hN
  change prefixMean f N - prefixMean (clamp K ∘ f) N ≤
    prefixMean g N - prefixMean (clamp K ∘ g) N + ε / 8 at hN
  change dist (prefixMean (clamp K ∘ f) N) (∫ x, clamp K x ∂(μ : Measure ℝ)) < ε / 8 at hfN
  change dist (prefixMean g N - prefixMean (clamp K ∘ g) N)
    (gm - ∫ x, clamp K x ∂(ν : Measure ℝ)) < ε / 8 at hgN
  change dist (prefixMean f N) fm < ε
  simp only [Real.dist_eq, abs_lt] at hKμ hKν
  rw [Real.dist_eq, abs_lt] at hfN hgN ⊢
  exact ⟨by linarith only [hfN.1, hKμ.1, hlower N, hε],
    by linarith only [hN, hfN.2, hgN.2, hKμ.2, hKν.1, hε]⟩

end

end CAFrequency
