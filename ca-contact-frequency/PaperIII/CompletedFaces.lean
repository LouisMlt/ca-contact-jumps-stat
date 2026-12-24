import CAFrequency.CAFaceDiscrepancy

/-! The completed-face counting argument of Corollaries 1 and 2. -/
open Filter CAFrequency FixedLevelFaithful
open scoped BigOperators Topology
namespace PaperIII
noncomputable section

private theorem sum_spacing {c : ℕ → ℕ} (hc : StrictMono c) (J : ℕ) :
    (∑ j ∈ Finset.range J, (caContactSpacing c j : ℝ)) = (c J : ℝ) - c 0 := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, ih, caContactSpacing, Nat.cast_sub (hc.monotone (Nat.le_succ J))]
    ring

/-- The completed-face limits in Corollary 1, expressed using ratios
to the final index and the completed transition mass. -/
def CompletedFaceLimits (a c : ℕ → ℕ) : Prop :=
    Tendsto (fun J => (∑ j ∈ Finset.range J, (caContactSpacing c j : ℝ)) / c J) atTop (𝓝 1) ∧
    Tendsto (fun J => (∑ j ∈ Finset.range J, (caPrimeJumpSize a c j : ℝ)) / c J) atTop (𝓝 1) ∧
    Tendsto (prefixMean (fun j => (caContactSpacing c j : ℝ))) atTop atTop ∧
    Tendsto (prefixMean (fun j => (caPrimeJumpSize a c j : ℝ))) atTop atTop ∧
    ∀ M : ℕ, Tendsto (fun J =>
      (∑ j ∈ (Finset.range J).filter (fun j => M ≤ caPrimeJumpSize a c j), (caContactSpacing c j : ℝ)) /
        (∑ j ∈ Finset.range J, (caContactSpacing c j : ℝ))) atTop (𝓝 1)

/-- The completed faces of any zero-density family of unique CA endpoints.
The prefix ending at `c J` contains exactly the first `J` completed faces. -/
theorem completed_face_divergence {a c : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ} {B : ℕ}
    {p : ℕ → Prop} (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hB : ClassicalCAMaxMultiplicityBound B) (hsc : CAThresholdScales a z γ)
    (hc : StrictMono c) (hp : ∀ i, p i ↔ ∃ j, c j = i)
    (hu : ∀ j, ∃ ε, UniqueCAMax ε (a (c j)))
    (hd : Tendsto (prefixMean (indicator p)) atTop (𝓝 0)) : CompletedFaceLimits a c := by
  let L (J : ℕ) := ∑ j ∈ Finset.range J, (caContactSpacing c j : ℝ)
  let W (J : ℕ) := ∑ j ∈ Finset.range J, (caPrimeJumpSize a c j : ℝ)
  let E (J : ℕ) := ((exceptionalCAEdges a (c J)).card : ℝ)
  have htop : Tendsto (fun J => (c J : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hc.tendsto_atTop
  have hjc : Tendsto (fun J : ℕ => (J : ℝ) / c J) atTop (𝓝 0) :=
    (hd.comp hc.tendsto_atTop).congr (contact_density_at_contact hc hp)
  have hpos : ∀ᶠ J : ℕ in atTop, 0 < (J : ℝ) ∧ 0 < (c J : ℝ) := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), htop.eventually_gt_atTop 0] with J hJ hC
    exact ⟨Nat.cast_pos.mpr hJ, hC⟩
  have hratio : Tendsto (fun J : ℕ => (c J : ℝ) / J) atTop atTop := by
    have h : Tendsto (fun J : ℕ => (J : ℝ) / c J) atTop (𝓝[Set.Ioi 0] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hjc,hpos.mono (fun _ h => div_pos h.1 h.2)⟩
    refine h.inv_tendsto_nhdsGT_zero.congr (fun J => ?_)
    exact inv_div _ _
  have hL : Tendsto (fun J => L J / c J) atTop (𝓝 1) := by
    have H := ((tendsto_inv_atTop_zero.comp htop).const_mul (c 0 : ℝ)).const_sub 1
    rw [mul_zero, sub_zero] at H
    refine H.congr' ?_
    filter_upwards [hpos] with J hJ
    change 1 - (c 0 : ℝ) * (c J : ℝ)⁻¹ =
      (∑ j ∈ Finset.range J, (caContactSpacing c j : ℝ)) / c J
    rw [sum_spacing hc, sub_div, div_self hJ.2.ne', div_eq_mul_inv]
  have hE : Tendsto (fun J => E J / c J) atTop (𝓝 0) :=
    (exceptionalCAEdges_density_zero ha hz hB hsc).comp hc.tendsto_atTop
  have hstep (j : ℕ) : (caPrimeJumpSize a c j : ℝ) ≤ caContactSpacing c j ∧
      (caContactSpacing c j : ℝ) ≤ caPrimeJumpSize a c j + caFaceExceptionalCount a c j := by
    have h := hc (Nat.lt_succ_self j)
    refine ⟨Nat.cast_le.mpr (ca_omega_quotient_le_spacing ha hz h (hu j) (hu (j+1))), ?_⟩
    have he := ca_spacing_sub_exceptional_le_omega_quotient ha hz h (hu j) (hu (j+1))
    change caContactSpacing c j - caFaceExceptionalCount a c j ≤ caPrimeJumpSize a c j at he
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr (by omega)
  have hW : Tendsto (fun J => W J / c J) atTop (𝓝 1) := by
    have hLower := hL.sub hE
    rw [sub_zero] at hLower
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower hL ?_ ?_
    · filter_upwards [hpos] with J hJ
      have h := Finset.sum_le_sum (s := Finset.range J) (fun j _ => (hstep j).2)
      rw [Finset.sum_add_distrib] at h
      change L J ≤ W J + _ at h
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (by linarith [ca_cumulative_face_exceptional_count (a := a) hc J]) hJ.2.le
    · exact Eventually.of_forall (fun J => div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun j _ => (hstep j).1) (by positivity))
  have mean_top {S : ℕ → ℝ} (hS : Tendsto (fun J => S J / c J) atTop (𝓝 1)) :
      Tendsto (fun J : ℕ => (J : ℝ)⁻¹ * S J) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (hratio.const_mul_atTop (by norm_num : (0 : ℝ) < 1/2))
    filter_upwards [hpos, hS.eventually (Ioi_mem_nhds (by norm_num : (1/2 : ℝ) < 1))]
      with J hJ hS'
    have h := (lt_div_iff₀ hJ.2).mp hS'
    rw [← mul_div_assoc, mul_comm ((J : ℝ)⁻¹), ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right h.le hJ.1.le
  refine ⟨hL,hW,mean_top hL,mean_top hW,fun M => ?_⟩
  let S (J : ℕ) := ∑ j ∈ (Finset.range J).filter (fun j => M ≤ caPrimeJumpSize a c j),
    (caContactSpacing c j : ℝ)
  have hbad (J : ℕ) : L J - S J ≤ (M : ℝ)*J + E J := by
    have hpart := Finset.sum_filter_add_sum_filter_not (s := Finset.range J)
      (fun j => M ≤ caPrimeJumpSize a c j) (fun j => (caContactSpacing c j : ℝ))
    change S J + _ = L J at hpart
    have h₁ := Finset.sum_le_sum (s := (Finset.range J).filter (fun j => ¬ M ≤ caPrimeJumpSize a c j))
      (g := fun j => (M : ℝ) + caFaceExceptionalCount a c j) (fun j hj =>
        (hstep j).2.trans (add_le_add_left (Nat.cast_le.mpr
          (lt_of_not_ge (Finset.mem_filter.mp hj).2).le) _))
    have h₂ := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (fun j => ¬ M ≤ caPrimeJumpSize a c j) (Finset.range J))
      (fun j _ _ => show 0 ≤ (M : ℝ) + caFaceExceptionalCount a c j by positivity)
    have h := h₁.trans h₂
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_range] at h
    linarith only [h,hpart,ca_cumulative_face_exceptional_count (a := a) hc J]
  have hS : Tendsto (fun J => S J / c J) atTop (𝓝 1) := by
    have hLower := hL.sub ((hjc.const_mul (M : ℝ)).add hE)
    simp only [mul_zero, add_zero, sub_zero] at hLower
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLower hL ?_ ?_
    · filter_upwards [hpos] with J hJ
      change L J / c J - ((M : ℝ) * ((J : ℝ) / c J) + E J / c J) ≤ S J / c J
      rw [← mul_div_assoc, ← add_div, ← sub_div]
      exact div_le_div_of_nonneg_right (by linarith [hbad J]) hJ.2.le
    · exact Eventually.of_forall (fun J => div_le_div_of_nonneg_right
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity))
        (by positivity))
  have H := hS.div hL one_ne_zero
  rw [div_one] at H
  refine H.congr' ?_
  filter_upwards [hpos] with J hJ
  exact div_div_div_cancel_right₀ hJ.2.ne' _ _

end
end PaperIII
