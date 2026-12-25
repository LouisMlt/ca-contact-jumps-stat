import PaperIII.FamilyFaces
import PaperIII.FaceCounts

/-! The unfinished face at a cutoff has negligible relative length for the
two arithmetic families. -/
open CAFrequency FixedLevelFaithful Filter Set
open scoped BigOperators Topology
namespace PaperIII
noncomputable section

/-- The number of completed gaps through a zero-based state cutoff. -/
def completedFaceCount (c : ℕ → ℕ) (hc : StrictMono c) (N : ℕ) : ℕ :=
  Nat.find (show ∃ j, N < c (j+1) from ⟨N,(Nat.lt_succ_self N).trans_le hc.le_apply⟩)

private theorem completedFaceCount_bracket {c : ℕ → ℕ} (hc : StrictMono c) {N : ℕ}
    (hN : c 0 ≤ N) : c (completedFaceCount c hc N) ≤ N ∧ N < c (completedFaceCount c hc N+1) := by
  let h : ∃ j, N < c (j+1) := ⟨N,(Nat.lt_succ_self N).trans_le hc.le_apply⟩
  change c (Nat.find h) ≤ N ∧ N < c (Nat.find h+1)
  refine ⟨?_,Nat.find_spec h⟩
  cases hm : Nat.find h with
  | zero => exact hN
  | succ m => exact le_of_not_gt (Nat.find_min h (show m < Nat.find h by rw [hm]; omega))

private theorem completedFaceCount_atTop {c : ℕ → ℕ} (hc : StrictMono c) :
    Tendsto (completedFaceCount c hc) atTop atTop := by
  refine tendsto_atTop.2 fun j => ?_
  filter_upwards [eventually_ge_atTop (c j)] with N hN
  obtain ⟨_,h⟩ := completedFaceCount_bracket hc ((hc.monotone (Nat.zero_le j)).trans hN)
  exact Nat.le_of_lt_succ (hc.lt_iff_lt.mp (hN.trans_lt h))

private theorem index_ratio_of_threshold_locality {a c : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ}
    (hc : StrictMono c) (hsc : CAThresholdScales a z γ)
    (hspan : Tendsto (fun j => Real.log (z (c (j+1)-1))-Real.log (z (c j))) atTop (𝓝 0)) :
    Tendsto (fun j => (c j : ℝ)/c (j+1)) atTop (𝓝 1) := by
  have htop : Tendsto (fun j => c (j+1)) atTop atTop := hc.tendsto_atTop.comp (tendsto_add_atTop_nat 1)
  have hcpos (j : ℕ) : 0 < c (j+1) := (Nat.zero_le (c j)).trans_lt (hc (Nat.lt_succ_self j))
  have hstep : Tendsto (fun j => Real.log (z (c (j+1)))-Real.log (z (c (j+1)-1))) atTop (𝓝 0) := by
    refine ((tendsto_logThreshold_succ_sub hsc).comp ((tendsto_sub_atTop_nat 1).comp htop)).congr ?_
    intro j
    change Real.log (z (c (j+1)-1+1))-Real.log (z (c (j+1)-1)) = _
    rw [Nat.sub_add_cancel (hcpos j)]
  have he := (hsc.threshold.comp htop).sub (hsc.threshold.comp hc.tendsto_atTop)
  rw [sub_zero] at he
  have hdiff := (hstep.add hspan).sub he
  simp only [add_zero,sub_zero] at hdiff
  have H : Tendsto (fun j => caIndexLog (c (j+1))-caIndexLog (c j)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.squeeze hdiff ?_ ?_
    · intro j
      exact sub_nonneg.mpr (Real.log_le_log (by positivity)
        (by gcongr; exact (hc (Nat.lt_succ_self j)).le))
    · intro j
      have hA (i : ℕ) : 0 < caIndexLog i := Real.log_pos (by linarith only [Nat.cast_nonneg (α := ℝ) i])
      have hB : Real.log (caIndexLog (c j)) ≤ Real.log (caIndexLog (c (j+1))) := by
        apply Real.log_le_log (hA _)
        exact Real.log_le_log (by positivity) (by gcongr; exact (hc (Nat.lt_succ_self j)).le)
      change caIndexLog (c (j+1))-caIndexLog (c j) ≤
        (Real.log (z (c (j+1)))-Real.log (z (c (j+1)-1))+
          (Real.log (z (c (j+1)-1))-Real.log (z (c j))))-
        ((Real.log (z (c (j+1)))-(caIndexLog (c (j+1))+Real.log (caIndexLog (c (j+1)))))-
          (Real.log (z (c j))-(caIndexLog (c j)+Real.log (caIndexLog (c j)))))
      linarith only [hB]
  have HR : Tendsto (fun j => ((c j : ℝ)+2)/((c (j+1) : ℝ)+2)) atTop (𝓝 1) := by
    have H' := (Real.continuous_exp.continuousAt.tendsto).comp H.neg
    rw [neg_zero,Real.exp_zero] at H'
    refine H'.congr fun j => ?_
    change Real.exp (-(caIndexLog (c (j+1))-caIndexLog (c j))) = _
    rw [neg_sub,caIndexLog,caIndexLog,Real.exp_sub,Real.exp_log (by positivity),Real.exp_log (by positivity)]
  have hsmall := (tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.comp htop)).const_mul (2 : ℝ)
  rw [mul_zero] at hsmall
  have HL := HR.sub hsmall
  rw [sub_zero] at HL
  refine HL.squeeze tendsto_const_nhds ?_ ?_
  · intro j
    have h := div_le_div_of_nonneg_left (show 0 ≤ (c j : ℝ)+2 by positivity)
      (Nat.cast_pos.mpr (hcpos j)) (show (c (j+1) : ℝ) ≤ (c (j+1) : ℝ)+2 by linarith)
    change ((c j : ℝ)+2)/((c (j+1) : ℝ)+2)-2*(c (j+1) : ℝ)⁻¹ ≤ _
    rw [add_div (c j : ℝ) 2 (c (j+1) : ℝ),div_eq_mul_inv (2 : ℝ)] at h
    change _ ≤ (c j : ℝ)/(c (j+1) : ℝ)
    linarith only [h]
  · intro j
    exact (div_le_one (Nat.cast_pos.mpr (hcpos j))).mpr (Nat.cast_le.mpr (hc (Nat.lt_succ_self j)).le)

private theorem cutoff_endpoint_ratio {c : ℕ → ℕ} (hc : StrictMono c)
    (h : Tendsto (fun j => (c j : ℝ)/c (j+1)) atTop (𝓝 1)) :
    Tendsto (fun N => (c (completedFaceCount c hc N) : ℝ)/N) atTop (𝓝 1) := by
  refine (h.comp (completedFaceCount_atTop hc)).squeeze' tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (max 1 (c 0))] with N hN
    obtain ⟨_,hr⟩ := completedFaceCount_bracket hc ((le_max_right ..).trans hN)
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr (zero_lt_one.trans_le
      ((le_max_left ..).trans hN))) (Nat.cast_le.mpr hr.le)
  · filter_upwards [eventually_ge_atTop (max 1 (c 0))] with N hN
    obtain ⟨hl,_⟩ := completedFaceCount_bracket hc ((le_max_right ..).trans hN)
    exact (div_le_one (Nat.cast_pos.mpr (zero_lt_one.trans_le ((le_max_left ..).trans hN)))).mpr
      (Nat.cast_le.mpr hl)

/-- Face limits through the last completed face at an arbitrary state cutoff.
The lengths, total jump and large-jump length are normalized by the cutoff. -/
def ArbitraryCutoffFaceLimits (a c : ℕ → ℕ) (hc : StrictMono c) : Prop :=
  let J := completedFaceCount c hc
  Tendsto (fun N => (c (J N) : ℝ)/N) atTop (𝓝 1) ∧
  Tendsto (fun N => (∑ j ∈ Finset.range (J N), (caContactSpacing c j : ℝ))/N) atTop (𝓝 1) ∧
  Tendsto (fun N => (∑ j ∈ Finset.range (J N), (caPrimeJumpSize a c j : ℝ))/N) atTop (𝓝 1) ∧
  Tendsto (fun N => prefixMean (fun j => (caContactSpacing c j : ℝ)) (J N)) atTop atTop ∧
  Tendsto (fun N => prefixMean (fun j => (caPrimeJumpSize a c j : ℝ)) (J N)) atTop atTop ∧
  ∀ M : ℕ, Tendsto (fun N =>
    (∑ j ∈ (Finset.range (J N)).filter (fun j => M ≤ caPrimeJumpSize a c j), (caContactSpacing c j : ℝ))/N)
    atTop (𝓝 1)

/-- Arbitrary-cutoff extension after Corollary 1, using the locality of
Theorem 4 for the two arithmetic families. -/
theorem ca_arithmetic_arbitrary_cutoff_of_completed {a c : ℕ → ℕ} {z : ℕ → ℝ} {γ c₀ : ℝ} {k : ℕ}
    {f : ℝ → ℝ} (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hk : 0 < k) (hc₀ : 0 < c₀)
    (hfamily : (∃ b β : ℝ, 0 < b ∧ 0 < β ∧ β < 1 ∧ f = arithmeticPower b β) ∨
      ∃ b η : ℝ, 0 < b ∧ 1 < η ∧ f = arithmeticLogPower b η)
    (hquant : CAQuantitativeLogScales a z γ (unconditionalCAError c₀))
    (hc : StrictMono c) (hface : ∀ j, AdjacentContacts (abscissa f a) (caY k a) (c j) (c (j+1)))
    (hcomp : CompletedFaceLimits a c) :
    ArbitraryCutoffFaceLimits a c hc := by
  have ⟨_,hLoc⟩ := ca_arithmetic_face_locality ha hz hsc hk hfamily (Or.inl ⟨c₀,hc₀,rfl⟩) hquant
  have hspan : Tendsto (fun j => Real.log (z (c (j+1)-1))-Real.log (z (c j))) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hε' : 0 < Real.exp (ε/2)-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (half_pos hε))
    filter_upwards [hc.tendsto_atTop.eventually (hLoc _ hε')] with j hj
    have hl := hj _ (hface j)
    rw [show 1+(Real.exp (ε/2)-1) = Real.exp (ε/2) by ring] at hl
    have hz0 (i : ℕ) : 0 < z i := zero_lt_one.trans (hz.2.1 i)
    have H := Real.log_le_log (div_pos (hz0 _) (hz0 _)) hl
    rw [Real.log_div (hz0 _).ne' (hz0 _).ne',Real.log_exp] at H
    have h : c j < c (j+1) := hc (Nat.lt_succ_self j)
    have he := Real.log_le_log (hz0 (c j)) (hz.1 (show c j ≤ c (j+1)-1 by omega))
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (sub_nonneg.mpr he)]
    exact H.trans_lt (half_lt_self hε)
  let J := completedFaceCount c hc
  have hJ := completedFaceCount_atTop hc
  have hcut := cutoff_endpoint_ratio hc (index_ratio_of_threshold_locality hc hsc hspan)
  obtain ⟨hL,hW,hmL,hmW,hlarge⟩ := hcomp
  have hnorm {S : ℕ → ℝ} (hs : Tendsto (fun j => S j/c j) atTop (𝓝 1)) :
      Tendsto (fun N => S (J N)/N) atTop (𝓝 1) := by
    have H := (hs.comp hJ).mul hcut
    rw [one_mul] at H
    refine H.congr' ?_
    filter_upwards [(hc.tendsto_atTop.comp hJ).eventually_gt_atTop 0] with N hN
    change S (J N)/(c (J N) : ℝ)*((c (J N) : ℝ)/N) = _
    rw [← mul_div_assoc,div_mul_cancel₀ _ (Nat.cast_pos.mpr hN).ne']
  refine ⟨hcut,hnorm hL,hnorm hW,hmL.comp hJ,hmW.comp hJ,fun M => ?_⟩
  have H := ((hlarge M).comp hJ).mul (hnorm hL)
  rw [one_mul] at H
  refine H.congr' ?_
  have hL' := (hL.comp hJ).eventually (Ioi_mem_nhds zero_lt_one)
  filter_upwards [hL'] with N hN
  let L : ℝ := ∑ j ∈ Finset.range (J N), (caContactSpacing c j : ℝ)
  let S : ℝ := ∑ j ∈ (Finset.range (J N)).filter (fun j => M ≤ caPrimeJumpSize a c j), (caContactSpacing c j : ℝ)
  change 0 < L/(c (J N) : ℝ) at hN
  have hL0 := (div_pos_iff.mp hN).resolve_right (fun h => (Nat.cast_nonneg (α := ℝ) _).not_gt h.2)
  change S/L*(L/(N : ℝ)) = S/(N : ℝ)
  rw [← mul_div_assoc,div_mul_cancel₀ _ hL0.1.ne']


private theorem adjacentContacts_of_late_enumeration {x y : ℕ → ℝ} {c : ℕ → ℕ} {N : ℕ}
    (hc : StrictMono c) (h : ∀ i, (N ≤ i ∧ contact x y i) ↔ ∃ j, c j = i) (j : ℕ) :
    AdjacentContacts x y (c j) (c (j+1)) := by
  have hl := (h (c j)).mpr ⟨j,rfl⟩
  have hr := (h (c (j+1))).mpr ⟨j+1,rfl⟩
  refine ⟨hc (Nat.lt_succ_self j),hl.2.2,hr.2.2,?_⟩
  intro i hli hir hi
  obtain ⟨m,hm⟩ := (h i).mp ⟨hl.1.trans hli.le,(Nat.zero_le (c j)).trans_lt hli,hi⟩
  subst i
  have h₁ := hc.lt_iff_lt.mp hli
  have h₂ := hc.lt_iff_lt.mp hir
  omega

/-- The arithmetic cutoff limits for each increasing enumeration of the
same late contact set. -/
def LateArbitraryCutoffFaceLimits (a : ℕ → ℕ) (p : ℕ → Prop) : Prop :=
  ∃ N : ℕ, (∃ c : ℕ → ℕ, StrictMono c ∧ ∀ i, (N ≤ i ∧ p i) ↔ ∃ j, c j = i) ∧
    ∀ (c : ℕ → ℕ) (hc : StrictMono c), (∀ i, (N ≤ i ∧ p i) ↔ ∃ j, c j = i) →
      (∀ j, a (c j) ∣ a (c (j+1))) ∧ ArbitraryCutoffFaceLimits a c hc

/-- Both arithmetic families satisfy the completed-face limits at arbitrary
cutoffs, for every complete enumeration of the sufficiently late contacts. -/
theorem ca_arithmetic_families_cutoff_faces {a : ℕ → ℕ} {z : ℕ → ℝ} {γ c₀ b β η : ℝ} {k B : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hB : ClassicalCAMaxMultiplicityBound B) (hsc : CAThresholdScales a z γ)
    (hpnt : PrimeRankAsymptotic) (hk : 0 < k) (hb : 0 < b) (hβ : 0 < β) (hβ1 : β < 1)
    (hη : 1 < η) (hsieve : SelbergTupleUpperBound) (hmajor : TupleSingularSeriesMajorant)
    (hmean : TotientRatioPowerMean) (hc₀ : 0 < c₀)
    (hquant : CAQuantitativeLogScales a z γ (unconditionalCAError c₀)) :
    ∀ f ∈ ({arithmeticPower b β,arithmeticLogPower b η} : Set (ℝ → ℝ)),
      LateArbitraryCutoffFaceLimits a (contact (abscissa f a) (caY k a)) := by
  obtain ⟨hA,hQ⟩ := ca_arithmetic_families_completed_faces ha hz hB hsc hpnt hk hb hβ hβ1 hη hsieve hmajor hmean
  intro f hf
  have hF {f : ℝ → ℝ}
      (hfamily : (∃ b β : ℝ, 0 < b ∧ 0 < β ∧ β < 1 ∧ f = arithmeticPower b β) ∨
        ∃ b η : ℝ, 0 < b ∧ 1 < η ∧ f = arithmeticLogPower b η)
      (hfaces : LateCompletedFaceLimits a (contact (abscissa f a) (caY k a))) :
      LateArbitraryCutoffFaceLimits a (contact (abscissa f a) (caY k a)) := by
    obtain ⟨T,hex,hh⟩ := hfaces
    refine ⟨T,hex,fun c hc hcp => ?_⟩
    obtain ⟨hD,hC⟩ := hh c hc hcp
    exact ⟨hD,ca_arithmetic_arbitrary_cutoff_of_completed ha hz hsc hk hc₀ hfamily hquant hc
      (adjacentContacts_of_late_enumeration hc hcp) hC⟩
  rcases (show f = arithmeticPower b β ∨ f = arithmeticLogPower b η by simpa using hf) with rfl | rfl
  · exact hF (Or.inl ⟨b,β,hb,hβ,hβ1,rfl⟩) hA
  · exact hF (Or.inr ⟨b,η,hb,hη,rfl⟩) hQ

/-- Equation (5) with the incoming threshold of the last state in a
prefix of length `N`. -/
theorem ca_arithmetic_RH_contact_count_lower_at_incoming_threshold
    {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ} {k B : ℕ} {f : ℝ → ℝ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hB : ClassicalCAMaxMultiplicityBound B)
    (hpnt : PrimeCountingAsymptotic) (hk : 0 < k)
    (hfamily : (∃ b β : ℝ, 0 < b ∧ 0 < β ∧ β < 1 ∧ f = arithmeticPower b β) ∨
      ∃ b η : ℝ, 0 < b ∧ 1 < η ∧ f = arithmeticLogPower b η)
    (hquant : CAQuantitativeLogScales a z γ rhCAError) (hcount : RHPrimeCountingError) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in atTop,
      c*(Real.sqrt (z (N-2))*slopeEnvelopeDecay f k (Real.log (z (N-2)))/(Real.log (z (N-2)))^2) ≤
        (fullContactCount (abscissa f a) (caY k a) N : ℝ) := by
  classical
  obtain ⟨c,hc,H⟩ := ca_arithmetic_RH_contact_count_lower ha hz hsc hB hpnt hk hfamily hquant hcount
  refine ⟨c,hc,((tendsto_sub_atTop_nat 2).eventually H).mono fun N h => h.trans ?_⟩
  apply Nat.cast_le.mpr
  unfold fullContactCount
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (Nat.sub_le N 2)))

end
end PaperIII
