import PaperIII.RobinMarginBounds
import PaperIII.TiedRobinBounds

/-! The two remaining quantitative assertions in Theorem 5, with the
published Ramanujan estimates supplied at unique classical states. -/
open CAFrequency FixedLevelFaithful Filter
open scoped Topology
namespace PaperIII
noncomputable section

theorem ca_max_preserving_fitted_slope_ramanujan {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ} {k B : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hB : ClassicalCAMaxMultiplicityBound B) (hk : 0 < k)
    (hRobin : StrictRobinOnTail a γ)
    (hc : 0 < ramanujanLowerConstant γ) (hC : ramanujanLowerConstant γ ≤ ramanujanUpperConstant γ)
    (hRam : CARamanujanUniqueStateBounds a γ (ramanujanLowerConstant γ) (ramanujanUpperConstant γ)) :
    let x := abscissa (robinPower k) a
    let y := caY k a
    ∃ (v : ℕ → ℕ) (hv : StrictMono v) (hv0 : v 0 = 0),
      (∀ j, AdjacentContacts x y (v j) (v (j+1))) ∧
        (∀ i, IsContact x y i ↔ ∃ j, v j = i) ∧
        ∃ b C : ℝ, 0 < b ∧ 0 < C ∧ ∀ᶠ i in atTop,
          let μ := fittedSlope x y v hv hv0 i
          b*(Real.sqrt (time a i))⁻¹ ≤ μ-(Real.exp γ)^k ∧
            μ-(Real.exp γ)^k ≤ C*(Real.sqrt (time a i))⁻¹ := by
  have H := (ca_ramanujan_bounds_through_ties ha hz hsc hB hRam).to_coarse hc
  have h₁ := half_pos hc
  have h₂ : ramanujanLowerConstant γ/2 ≤ ramanujanUpperConstant γ+ramanujanLowerConstant γ/2 :=
    by linarith only [hc,hC]
  have hdef := robinDeficit_tendsto_zero_of_ramanujan ha hsc hk h₁ h₂ H
  have hcof := ca_max_preserving_cofinal ha hk hRobin hdef
  obtain ⟨v,hv,hv0,hface,hrepr⟩ := exists_complete_face_enumeration
    (abscissa_strict ha (robinPower_regular hk)) (caY_strictMono ha hk) (fun N => by
      obtain ⟨i,hi,hi'⟩ := hcof N
      exact ⟨i,hi,maxPreservingContact_contact hi'⟩)
  obtain ⟨b,C,hb,hC,H⟩ := ca_robin_fitted_excess_bounds ha hz hsc hk h₁ h₂ H hv hv0 hface
  refine ⟨v,hv,hv0,hface,hrepr,b,C,hb,hC,H.mono fun i hi => ?_⟩
  simpa only [exp_neg_half_log_time ha] using hi

theorem ca_max_preserving_mean_margin_ramanujan {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ} {k B : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hB : ClassicalCAMaxMultiplicityBound B) (hk : 0 < k)
    (hRobin : StrictRobinOnTail a γ)
    (hc : 0 < ramanujanLowerConstant γ) (hC : ramanujanLowerConstant γ ≤ ramanujanUpperConstant γ)
    (hRam : CARamanujanUniqueStateBounds a γ (ramanujanLowerConstant γ) (ramanujanUpperConstant γ)) :
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧ ∀ᶠ N in atTop,
      let m := prefixMean (margin (abscissa (robinPower k) a) (caY k a)) (N+1)
      b*(Real.sqrt (time a N))⁻¹ ≤ m ∧ m ≤ C*(Real.sqrt (time a N))⁻¹ := by
  have H := (ca_ramanujan_bounds_through_ties ha hz hsc hB hRam).to_coarse hc
  have h₁ := half_pos hc
  have h₂ : ramanujanLowerConstant γ/2 ≤ ramanujanUpperConstant γ+ramanujanLowerConstant γ/2 :=
    by linarith only [hc,hC]
  obtain ⟨b,C,hb,hC,H⟩ := ca_robin_mean_margin_two_sided ha hz hsc hk h₁ h₂ H hRobin
  refine ⟨b,C,hb,hC,H.mono fun N hN => ?_⟩
  simpa only [exp_neg_half_log_time ha] using hN

end
end PaperIII
