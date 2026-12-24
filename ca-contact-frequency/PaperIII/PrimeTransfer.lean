import PaperIII.Faces
import CAFrequency.CAThresholdGapLaw

/-! The injection of clean CA roots into prime ranks in Paper III §7. -/
open CAFrequency Filter FixedLevelFaithful
open scoped Topology
namespace PaperIII
noncomputable section

/-- For any test on a fixed gap block and any fixed enlargement 1+ε, clean
CA windows inject into the enlarged prime prefix, up to a finite prefix. -/
theorem clean_prefix_count_le {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ} {r : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hpnt : PrimeRankAsymptotic)
    {ε : ℝ} (hε : 0 < ε) (p : (Fin r → ℝ) → Prop) :
    ∃ J : ℕ, ∀ N : ℕ,
      prefixCount (fun i => SimplePrimeRun a (r+1) i ∧ p (thresholdGapBlock z r i)) N ≤
        J + prefixCount (fun j => p (primeGapBlock r j)) ⌈(1+ε)*(N : ℝ)⌉₊ := by
  classical
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (caPrimeRank_upper_of_primeRankAsymptotic ha hz hsc hpnt ε hε)
  refine ⟨J, fun N => ?_⟩
  let P (i : ℕ) := SimplePrimeRun a (r+1) i ∧ p (thresholdGapBlock z r i)
  let Q (j : ℕ) := p (primeGapBlock r j)
  let S := @Finset.filter ℕ P (Classical.decPred P) (Finset.range N)
  let T := @Finset.filter ℕ Q (Classical.decPred Q) (Finset.range ⌈(1+ε)*(N : ℝ)⌉₊)
  have memS {i : ℕ} : i ∈ S ↔ i ∈ Finset.range N ∧ P i :=
    @Finset.mem_filter ℕ P (Classical.decPred P) (Finset.range N) i
  let U := S.filter (fun i => J ≤ i)
  have hc : U.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (caPrimeRank z) ?_ ?_
    · intro i hi
      obtain ⟨hiS,hiJ⟩ := Finset.mem_filter.mp hi
      obtain ⟨hiN,hrun,htest⟩ := memS.mp hiS
      have hr := hJ i hiJ (by simpa using hrun 0 (Nat.succ_pos r))
      have hiN' : (i : ℝ) < N := by exact_mod_cast Finset.mem_range.mp hiN
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_ceil.mpr
        (hr.trans_lt (mul_lt_mul_of_pos_left hiN' (by linarith)))), ?_⟩
      change p (primeGapBlock r (caPrimeRank z i))
      exact (thresholdGapBlock_eq_primeGapBlock_of_simplePrimeRun ha hz hrun) ▸ htest
    · intro i hi j hj he
      have hgood (t : ℕ) (ht : t ∈ U) : ∃ p, SimpleFreshPrimeEdge a t p := by
        have hrun := (memS.mp (Finset.mem_filter.mp ht).1).2.1
        simpa using hrun 0 (Nat.succ_pos r)
      exact caPrimeRank_injOn_simpleFreshPrimeEdge ha hz (hgood i hi) (hgood j hj) he
  have hU : U ⊆ S := Finset.filter_subset ..
  have hrest : (S \ U).card ≤ J := by
    rw [← Finset.card_range J]
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hiS,hiU⟩ := Finset.mem_sdiff.mp hi
    exact Finset.mem_range.mpr (lt_of_not_ge (fun h => hiU (Finset.mem_filter.mpr ⟨hiS,h⟩)))
  have hdecomp := Finset.card_sdiff_of_subset hU
  unfold prefixCount
  change S.card ≤ J + T.card
  have hle := Finset.card_le_card hU
  omega

end
end PaperIII
