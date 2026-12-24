import PaperIII.Applications

open Filter CAFrequency FixedLevelFaithful
open scoped Topology
namespace PaperIII
noncomputable section

/-- The strict Robin inequality on the full comparison tail, in the
order-one coordinates. Robin (1984), Théorème 1, supplies this under RH. -/
def StrictRobinOnTail (a : ℕ → ℕ) (γ : ℝ) : Prop :=
  ∀ i, rho (a i) < Real.exp γ * Real.log (time a i)

/-- The vanishing fixed-order deficit on the complete CA tail. The
quantitative estimates in Paper III Lemma 4 imply this for each fixed order. -/
def CARobinDeficitLimit (a : ℕ → ℕ) (γ : ℝ) (k : ℕ) : Prop :=
  Tendsto (fun i => (Real.exp γ)^k * abscissa (robinPower k) a i - caY k a i)
    atTop (𝓝 0)

private theorem cofinal_of_positive_deficit {x y : ℕ → ℝ} {L : ℝ}
    (hL : 0 < L) (hx : ∀ i, 0 < x i) (hxTop : Tendsto x atTop atTop)
    (hd : ∀ i, y i - L*x i < 0)
    (hzero : Tendsto (fun i => y i - L*x i) atTop (𝓝 0)) :
    ∀ N, ∃ i > N, maxPreservingContact x y i := by
  classical
  intro N
  let base (i : ℕ) := y i-L*x i
  obtain ⟨p,hp,hmax⟩ := Finset.exists_max_image (Finset.range (N+1)) base
    ⟨0,Finset.mem_range.mpr (Nat.succ_pos N)⟩
  obtain ⟨j,hj⟩ := (hzero.eventually (Ioi_mem_nhds (hd p))).exists
  change base p < base j at hj
  let δ := (base j - base p)/(2*x j)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hj) (by positivity [hx j])
  let score (m : ℕ) := base m - δ*x m
  have hjscore : base p < score j := by
    dsimp [score,δ]
    field_simp [(hx j).ne']
    nlinarith only [hj,hx j]
  have htail : ∀ᶠ i in atTop, score i < score j := by
    filter_upwards [hxTop.eventually_gt_atTop (-(score j)/δ)] with i hi
    have h := (div_lt_iff₀ hδ).mp hi
    have hp := hd i
    change base i < 0 at hp
    dsimp [score]
    nlinarith only [h,hp]
  obtain ⟨K,hK⟩ := eventually_atTop.mp htail
  let F := Finset.range (max K (j+1))
  have hjF : j ∈ F := Finset.mem_range.mpr ((Nat.lt_succ_self j).trans_le (le_max_right ..))
  obtain ⟨i,hi,himax⟩ := Finset.exists_max_image F score ⟨j,hjF⟩
  have hiN : N < i := by
    by_contra! h
    have hp' := hmax i (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    have hS := himax j hjF
    dsimp only [score] at hS
    linarith only [hjscore,hS,hp',mul_pos hδ (hx i)]
  have hiS : score i < 0 := sub_neg_of_lt ((hd i).trans (mul_pos hδ (hx i)))
  refine ⟨i,hiN,(Nat.zero_le N).trans_lt hiN,L+δ,(add_pos hL hδ),-score i,by linarith,?_,?_⟩
  · intro m
    have hm : score m ≤ score i := by
      by_cases h : m ∈ F
      · exact himax m h
      · have h' := Nat.le_of_not_gt (fun hm => h (Finset.mem_range.mpr hm))
        exact (hK m ((le_max_left K (j+1)).trans h')).le.trans (himax j hjF)
    dsimp [score,base] at hm ⊢
    linarith only [hm, show (L+δ)*x m = L*x m + δ*x m by ring]
  · dsimp [score,base]
    ring

/-- Cofinality of the restricted maximum-preserving family, from the
strict Robin comparison and the established deficit limit. -/
theorem ca_max_preserving_cofinal {a : ℕ → ℕ} {γ : ℝ} {k : ℕ}
    (ha : CATailEnumeration a) (hk : 0 < k) (hRobin : StrictRobinOnTail a γ)
    (hdeficit : CARobinDeficitLimit a γ k) :
    ∀ N, ∃ i > N, maxPreservingContact (abscissa (robinPower k) a) (caY k a) i := by
  have hE := Real.exp_pos γ
  apply cofinal_of_positive_deficit (L := (Real.exp γ)^k) (pow_pos hE _)
  · exact fun i => pow_pos (zero_lt_one.trans (log_gt_one_on_tail (time_ge ha i))) _
  · exact (tendsto_pow_atTop hk.ne').comp (Real.tendsto_log_atTop.comp (time_top ha))
  · intro i
    have hρ := rho_pos ((tail_state_allowed ha i).1.choose_spec.1)
    have h := pow_lt_pow_left₀ (hRobin i) hρ.le hk.ne'
    change caY k a i - (Real.exp γ)^k * abscissa (robinPower k) a i < 0
    apply sub_neg.mpr
    simpa only [caY, Y, abscissa, robinPower, mul_pow] using h
  · unfold CARobinDeficitLimit at hdeficit
    simpa only [neg_sub, neg_zero] using hdeficit.neg

end
end PaperIII
