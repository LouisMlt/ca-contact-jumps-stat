module

public import CAFrequency.CACleanWindowGeometry
public import CAFrequency.FiniteMarginStatistics
public import Mathlib.MeasureTheory.Measure.Continuity

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology Classical

namespace CAFrequency

noncomputable section

theorem empiricalProbability_measureReal_eq_count {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (x : ℕ → Ω) (N : ℕ) {S : Set Ω} (hS : MeasurableSet S) :
    (empiricalProbability x N : Measure Ω).real S =
      (((Finset.range (N + 1)).filter (fun i => x i ∈ S)).card : ℝ) / (N + 1 : ℝ) := by
  classical
  rw [measureReal_empiricalProbability _ _ hS, prefixMean, div_eq_mul_inv, mul_comm, Nat.cast_succ]
  simp only [indicator, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

def upperGapTail {r : ℕ} (K : ℕ) : Set (Fin r → ℝ) :=
  ⋃ j : Fin r, (fun v => v j) ⁻¹' Ici (K : ℝ)

private theorem isClosed_upperGapTail {r : ℕ} (K : ℕ) : IsClosed (upperGapTail (r := r) K) :=
  isClosed_iUnion_of_finite (fun j => isClosed_Ici.preimage (continuous_apply j))

private theorem upperGapTail_antitone (r : ℕ) : Antitone (upperGapTail (r := r)) := by
  intro K L hKL v hv
  obtain ⟨j, hj⟩ := mem_iUnion.mp hv
  exact mem_iUnion.mpr ⟨j, (show (K : ℝ) ≤ L by exact_mod_cast hKL).trans hj⟩

private theorem iInter_upperGapTail_eq_empty (r : ℕ) : (⋂ K, upperGapTail (r := r) K) = ∅ := by
  ext v
  constructor
  · intro hv
    let M := (Finset.univ : Finset (Fin r)).sup (fun j => ⌈v j⌉₊)
    obtain ⟨j, hj⟩ := mem_iUnion.mp (mem_iInter.mp hv (M + 1))
    have hle : v j ≤ M := (Nat.le_ceil _).trans (by
      exact_mod_cast (Finset.le_sup (f := fun j => ⌈v j⌉₊) (Finset.mem_univ j)))
    change ((M + 1 : ℕ) : ℝ) ≤ v j at hj
    push_cast at hj
    linarith
  · simp

private theorem eventually_count_upperGapTail {r : ℕ} {x : ℕ → Fin r → ℝ}
    {μ : ProbabilityMeasure (Fin r → ℝ)} (h : Tendsto (empiricalProbability x) atTop (𝓝 μ))
    (ε : ℝ) (hε : 0 < ε) : ∃ K : ℕ, ∀ᶠ N : ℕ in atTop,
      (((Finset.range (N + 1)).filter (fun i => x i ∈ upperGapTail K)).card : ℝ) ≤ ε * (N + 1 : ℝ) := by
  classical
  have hlim := tendsto_measure_iInter_atTop (μ := (μ : Measure (Fin r → ℝ)))
    (fun K => (isClosed_upperGapTail K).measurableSet.nullMeasurableSet)
    (upperGapTail_antitone r) ⟨0, measure_ne_top _ _⟩
  rw [iInter_upperGapTail_eq_empty, measure_empty] at hlim
  obtain ⟨K, hK⟩ := (hlim.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.mpr hε))).exists
  refine ⟨K, ?_⟩
  have hupper := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h (isClosed_upperGapTail K)
  have hbound := eventually_lt_of_limsup_lt (hupper.trans_lt hK)
  filter_upwards [hbound] with N hN
  have hR := (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hN.le
  rw [← measureReal_def, ENNReal.toReal_ofReal hε.le,
    empiricalProbability_measureReal_eq_count _ _ (isClosed_upperGapTail K).measurableSet] at hR
  exact (div_le_iff₀ (by positivity)).mp hR

private theorem prefixMatching_of_compact_gap_comparison {r : ℕ} {Ω : Type*} [PseudoMetricSpace Ω]
    {x : ℕ → Fin r → ℝ} {μ : ProbabilityMeasure (Fin r → ℝ)}
    (hweak : Tendsto (empiricalProbability x) atTop (𝓝 μ))
    (a : ℕ → Ω) (U : (Fin r → ℝ) → Ω) (good : ℕ → Prop)
    (hgoodPrefix : ∀ η : ℝ, 0 < η → ∀ᶠ N in atTop,
      ∃ G : Finset ℕ, G ⊆ Finset.range N ∧ (∀ i ∈ G, good i) ∧
        (N : ℝ) - (G.card : ℝ) ≤ η * (N : ℝ))
    (hcompare : ∀ K : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, good i →
      (∀ j, x i j ≤ K) → dist (a i) (U (x i)) ≤ ε) : PrefixMatching a (U ∘ x) := by
  classical
  intro ε hε
  let η := ε / 4
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨K, hK⟩ := eventually_count_upperGapTail hweak η hη
  obtain ⟨A, hA⟩ := eventually_atTop.1 (hcompare K ε hε)
  have hcut : Tendsto (fun n : ℕ => n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  have hlarge := (Tendsto.const_mul_atTop hη (tendsto_natCast_atTop_atTop.comp hcut)).eventually_ge_atTop (A : ℝ)
  filter_upwards [hcut.eventually (hgoodPrefix η hη),
    hK, hlarge] with N hN hkN hAN
  obtain ⟨G, hG, hgood, hcard⟩ := hN
  let T := Finset.range (N + 1)
  let F := T.filter (fun i => x i ∈ upperGapTail K)
  let H := G \ (F ∪ Finset.range A)
  have hH : H ⊆ T := Finset.sdiff_subset.trans hG
  refine ⟨H, id, hH, by simpa using hH, Set.injOn_id _, ?_, ?_⟩
  · have hsmall : (T \ H).card ≤ (T \ G).card + F.card + A := by
      rw [show T \ H = (T \ G) ∪ (T ∩ (F ∪ Finset.range A)) by
        ext i; simp [H]; tauto]
      refine (Finset.card_union_le _ _).trans ?_
      have h := (Finset.card_le_card (Finset.inter_subset_right (s₁ := T) (s₂ := F ∪ Finset.range A))).trans
        (Finset.card_union_le F (Finset.range A))
      rw [Finset.card_range] at h
      omega
    rw [Finset.card_sdiff_of_subset hH, Finset.card_sdiff_of_subset hG] at hsmall
    have hsmallR : ((T.card - H.card : ℕ) : ℝ) ≤ ((T.card - G.card : ℕ) : ℝ) + F.card + A := by
      exact_mod_cast hsmall
    rw [Nat.cast_sub (Finset.card_le_card hH), Nat.cast_sub (Finset.card_le_card hG)] at hsmallR
    simp only [T, Finset.card_range, Nat.cast_succ] at hsmallR hcard
    change (F.card : ℝ) ≤ η * (N + 1 : ℝ) at hkN
    change (A : ℝ) ≤ η * ((N + 1 : ℕ) : ℝ) at hAN
    rw [Nat.cast_succ] at hAN
    dsimp [η] at hsmallR hcard hkN hAN
    linarith only [hsmallR, hcard, hkN, hAN, mul_nonneg hε.le (show 0 ≤ (N + 1 : ℝ) by positivity)]
  · intro i hi
    obtain ⟨hiG, hiF⟩ := Finset.mem_sdiff.mp hi
    have hiA : A ≤ i := le_of_not_gt fun h => hiF (Finset.mem_union_right _ (Finset.mem_range.mpr h))
    have hiT := hH hi
    have hiK : ∀ j : Fin r, x i j ≤ K := by
      intro j
      by_contra! h
      exact hiF (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiT, mem_iUnion.mpr ⟨j, h.le⟩⟩))
    exact hA i hiA (hgood i hiG) hiK

/- The window start is the observation index. Joint applications can use
several subwindows of the same threshold-gap block. -/
theorem ca_local_margin_weak_of_PG {a : ℕ → ℕ} {z : ℕ → ℝ} {γ α : ℝ} {k B : ℕ}
    (R : ℕ) (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hB : ClassicalCAMaxMultiplicityBound B) (hsc : CAThresholdScales a z γ)
    (hpnt : PrimeRankAsymptotic) (hPG : PrimeGapProductHypothesis) (hk : 0 < k) (hα : 0 < α) :
    Tendsto (empiricalProbability (fun i => localSignedSupportingMargin (caX α a) (caY k a) R
      (i + (R + 1)))) atTop
      (𝓝 ((exponentialGapProduct (localGapCount R)).map (unitWidthWindowMargin (1 - α) R))) := by
  classical
  let r := localGapCount R
  let x := thresholdGapBlock z r
  let U := unitWidthWindowMargin (1 - α) R
  have hx := ca_thresholdGapBlock_weak_of_PG ha hz hB hsc hpnt hPG
    (show 0 < r by unfold r localGapCount; omega)
  have hb : Tendsto (empiricalProbability (U ∘ x)) atTop
      (𝓝 ((exponentialGapProduct r).map U)) := by
    have hc := continuous_unitWidthWindowMargin (1 - α) R
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hx hc
    simpa only [empiricalProbability_map _ _ hc.measurable] using h
  apply empiricalProbability_tendsto_of_prefixMatching _ hb
  exact prefixMatching_of_compact_gap_comparison hx _ U (SimplePrimeRun a (2 * (R + 1)))
    (simplePrimeRun_prefix_count ha hz hB hsc _) (fun K ε hε =>
      (ca_clean_window_margin_uniform (K := K) R ha hz hsc hk hα ε hε).mono
        (fun i hi hgood hgaps => by simpa only [Real.dist_eq] using hi hgood hgaps))

/-- Restrict one joint gap array to the offsets needed by a single margin. -/
def subwindowGapBlock (R L u : ℕ) (hu : u ≤ L) (v : Fin (L + localGapCount R) → ℝ) :
    Fin (localGapCount R) → ℝ := fun j => v ⟨u + j.val, Nat.add_lt_add_of_le_of_lt hu j.isLt⟩

def jointUnitWidthMargins {ι : Type*} (δ : ℝ) (R L : ℕ) (u : ι → ℕ) (hu : ∀ j, u j ≤ L)
    (v : Fin (L + localGapCount R) → ℝ) : ι → ℝ :=
  fun j => unitWidthWindowMargin δ R (subwindowGapBlock R L (u j) (hu j) v)

theorem continuous_jointUnitWidthMargins {ι : Type*} (δ : ℝ) (R L : ℕ) (u : ι → ℕ)
    (hu : ∀ j, u j ≤ L) : Continuous (jointUnitWidthMargins δ R L u hu) :=
  continuous_pi fun _ => (continuous_unitWidthWindowMargin δ R).comp
    (continuous_pi fun _ => continuous_apply _)

theorem ca_joint_local_margin_weak_of_PG {a : ℕ → ℕ} {z : ℕ → ℝ} {γ α : ℝ} {k B : ℕ}
    {ι : Type*} [Fintype ι] (R L : ℕ) (u : ι → ℕ) (hu : ∀ j, u j ≤ L)
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hB : ClassicalCAMaxMultiplicityBound B) (hsc : CAThresholdScales a z γ)
    (hpnt : PrimeRankAsymptotic) (hPG : PrimeGapProductHypothesis) (hk : 0 < k) (hα : 0 < α) :
    Tendsto (empiricalProbability (fun i j => localSignedSupportingMargin (caX α a) (caY k a) R
      (i + u j + (R + 1)))) atTop
      (𝓝 ((exponentialGapProduct (L + localGapCount R)).map (jointUnitWidthMargins (1 - α) R L u hu))) := by
  let r := L + localGapCount R
  let arith (i : ℕ) (j : ι) := localSignedSupportingMargin (caX α a) (caY k a) R (i + u j + (R + 1))
  let U := jointUnitWidthMargins (1 - α) R L u hu
  let x := thresholdGapBlock z r
  have hx := ca_thresholdGapBlock_weak_of_PG ha hz hB hsc hpnt hPG
    (show 0 < r by unfold r localGapCount; omega)
  have hc := continuous_jointUnitWidthMargins (1 - α) R L u hu
  have hb : Tendsto (empiricalProbability (U ∘ x)) atTop (𝓝 ((exponentialGapProduct r).map U)) := by
    have h := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hx hc
    simpa only [empiricalProbability_map _ _ hc.measurable] using h
  apply empiricalProbability_tendsto_of_prefixMatching _ hb
  apply prefixMatching_of_compact_gap_comparison hx arith U (SimplePrimeRun a (L + 2 * (R + 1)))
    (simplePrimeRun_prefix_count ha hz hB hsc _)
  intro K ε hε
  have hcoord (j : ι) : ∀ᶠ i in atTop, SimplePrimeRun a (2 * (R + 1)) (i + u j) →
    (∀ v : Fin (localGapCount R), thresholdGapBlock z (localGapCount R) (i + u j) v ≤ K) →
      |arith i j - unitWidthWindowMargin (1 - α) R (thresholdGapBlock z (localGapCount R) (i + u j))| ≤ ε :=
    (tendsto_atTop_mono (fun i => Nat.le_add_right i (u j)) tendsto_id).eventually
      (ca_clean_window_margin_uniform (K := K) R ha hz hsc hk hα ε hε)
  filter_upwards [eventually_all.mpr hcoord] with i hi hclean hbound
  rw [dist_pi_le_iff hε.le]
  intro j
  have hr := hu j
  have hwin : SimplePrimeRun a (2 * (R + 1)) (i + u j) := by
    intro k hk'
    simpa only [add_assoc] using hclean (u j + k) (by omega)
  have hg (v : Fin (localGapCount R)) : thresholdGapBlock z (localGapCount R) (i + u j) v ≤ K := by
    simpa only [x, thresholdGapBlock, add_assoc] using hbound ⟨u j + v.val, by have := v.isLt; omega⟩
  have hslice : subwindowGapBlock R L (u j) (hu j) (x i) = thresholdGapBlock z (localGapCount R) (i + u j) := by
    funext v
    simp only [x, subwindowGapBlock, thresholdGapBlock, add_assoc]
  rw [Real.dist_eq]
  change |arith i j - unitWidthWindowMargin (1 - α) R (subwindowGapBlock R L (u j) (hu j) (x i))| ≤ ε
  rw [hslice]
  exact hi j hwin hg

end

end CAFrequency
