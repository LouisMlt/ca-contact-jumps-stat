import PaperIII.Transfer
import PaperIII.PrimeTransfer
import PaperIII.Slabs
import PaperIII.Curvature

open Filter CAFrequency
open scoped Topology BigOperators
namespace PaperIII
noncomputable section

/-- Lemma 5 in prime-rank form. The constant precedes both the slab thickness
and the additive tolerance in the upper bound. -/
def PrimeSlabAntiConcentration : Prop :=
  ∀ (r : ℕ), 0 < r → ∀ (K : ℝ), 0 < K →
    ∀ (v : Fin r → ℝ), v ≠ 0 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (c η : ℝ), 0 < η → η ≤ 1 →
        ∀ δ : ℝ, 0 < δ → ∀ᶠ N in atTop,
          prefixMean (indicator (fun j =>
            (∀ h, primeGapBlock r j h ≤ K) ∧
              |(∑ h, v h * primeGapBlock r j h) - c| ≤ η)) N ≤ C * Real.sqrt η + δ

/-- Uniform approximation (14) at the actual two faces of a contact. The
window starts at the left endpoint and includes both faces. -/
def ShortFaceExpansion (a : ℕ → ℕ) (z x y : ℕ → ℝ) (κ : ℝ) : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → ∀ K : ℝ, 0 < K → ∀ δ : ℝ, 0 < δ →
    ∀ᶠ u in atTop, SimplePrimeRun a (m+n) u →
      (∀ h, thresholdGapBlock z (m+n-1) u h ≤ K) →
      AdjacentContacts x y u (u+m) → AdjacentContacts x y (u+m) (u+m+n) →
      |margin x y (u+m) - faceAffine m n κ (thresholdGapBlock z (m+n-1) u)| ≤ δ

private theorem indicator_le_of_imp {p q : ℕ → Prop} {i : ℕ} (h : p i → q i) :
    indicator p i ≤ indicator q i := by
  classical
  by_cases hp : p i
  · simp [indicator, hp, h hp]
  · simpa only [indicator, hp, ite_false] using indicator_nonneg q i

private theorem indicator_le_or {p q r : ℕ → Prop} {i : ℕ} (h : p i → q i ∨ r i) :
    indicator p i ≤ indicator q i + indicator r i := by
  classical
  by_cases hp : p i
  · have hh : indicator p i = 1 := by simp [indicator, hp]
    rcases h hp with hq | hr
    · have hq' : indicator q i = 1 := by simp [indicator, hq]
      linarith only [hh, hq', indicator_nonneg r i]
    · have hr' : indicator r i = 1 := by simp [indicator, hr]
      linarith only [hh, hr', indicator_nonneg q i]
  · simpa only [indicator, hp, ite_false] using add_nonneg (indicator_nonneg q i) (indicator_nonneg r i)

private theorem prefixMean_clean_misses_le {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ} {B : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hB : ClassicalCAMaxMultiplicityBound B) (hsc : CAThresholdScales a z γ) (r : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, prefixMean (indicator (fun i => ¬ SimplePrimeRun a r i)) N ≤ ε := by
  classical
  filter_upwards [simplePrimeRun_prefix_count ha hz hB hsc r ε hε, eventually_gt_atTop 0]
    with N hG hN
  obtain ⟨G, hGsub, hrun, hmass⟩ := hG
  have hh : prefixCount (fun i => ¬ SimplePrimeRun a r i) N ≤ ((Finset.range N) \ G).card := by
    unfold prefixCount
    apply Finset.card_le_card
    intro i hi
    let P (i : ℕ) := ¬ SimplePrimeRun a r i
    obtain ⟨hiN,hiRun⟩ := (@Finset.mem_filter ℕ P (Classical.decPred P) (Finset.range N) i).mp hi
    exact Finset.mem_sdiff.mpr ⟨hiN, fun hiG => hiRun (hrun i hiG)⟩
  have hc : (prefixCount (fun i => ¬ SimplePrimeRun a r i) N : ℝ) ≤ (N : ℝ) - G.card := by
    have hh' : (prefixCount (fun i => ¬ SimplePrimeRun a r i) N : ℝ) ≤ (((Finset.range N) \ G).card : ℝ) :=
      Nat.cast_le.mpr hh
    rwa [Finset.card_sdiff_of_subset hGsub, Finset.card_range,
      Nat.cast_sub ((Finset.card_le_card hGsub).trans_eq (Finset.card_range N))] at hh'
  rw [prefixMean_indicator_eq, div_le_iff₀ (Nat.cast_pos.mpr hN)]
  exact hc.trans hmass

private theorem prefixMean_shift {g : ℕ → ℝ} {L : ℝ}
    (hg : Tendsto (prefixMean g) atTop (𝓝 L)) (j : ℕ) :
    Tendsto (prefixMean (fun i => g (i+j))) atTop (𝓝 L) := by
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hratio : Tendsto (fun N : ℕ => ((N+j : ℕ) : ℝ) / N) atTop (𝓝 1) := by
    have H := ((tendsto_inv_atTop_zero.comp hN).const_mul (j : ℝ)).const_add 1
    simp only [mul_zero, add_zero] at H
    refine H.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN'
    simp only [Nat.cast_add, Function.comp_apply]
    field_simp [(Nat.cast_pos.mpr hN').ne']
  have H := (hratio.mul (hg.comp (tendsto_add_atTop_nat j))).sub
    (tendsto_const_nhds.div_atTop hN (a := ∑ x ∈ Finset.range j, g x))
  simp only [one_mul, sub_zero] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN'
  have hN0 : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN').ne'
  have hNj : ((j+N : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < j+N)).ne'
  simp only [Function.comp_apply, prefixMean, add_comm N j, Finset.sum_range_add]
  field_simp [hN0, hNj]
  ring

private theorem gap_window_tail_le {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ}
    (hz : SharedThresholdCoordinates a z) (hsc : CAThresholdScales a z γ) (r : ℕ)
    {K δ : ℝ} (hK : 0 < K) (hδ : 0 < δ) :
    ∀ᶠ N in atTop, prefixMean (indicator (fun u => ∃ j, K < thresholdGapBlock z r u j)) N ≤
      (r : ℝ) / K + δ := by
  let g (i : ℕ) := ∑ j : Fin r, thresholdGapBlock z r i j / K
  have hg (i : ℕ) (j : Fin r) : 0 ≤ thresholdGapBlock z r i j / K :=
    div_nonneg (thresholdGaps_nonneg hz.1 hz.2.1 _) hK.le
  have hpoint (i : ℕ) : indicator (fun u => ∃ j, K < thresholdGapBlock z r u j) i ≤ g i := by
    classical
    unfold indicator
    split
    · obtain ⟨j,hj⟩ := ‹∃ j, K < thresholdGapBlock z r i j›
      exact ((le_div_iff₀ hK).mpr (by simpa using hj.le)).trans
        (Finset.single_le_sum (fun j _ => hg i j) (Finset.mem_univ _))
    · exact Finset.sum_nonneg fun j _ => hg i j
  have hlim : Tendsto (prefixMean g) atTop (𝓝 ((r : ℝ) / K)) := by
    have H := tendsto_finsetSum (Finset.univ : Finset (Fin r)) fun j _ =>
      ((prefixMean_shift (ca_threshold_gap_empirical_mean_of_threshold_scales hz hsc) j.val).div_const K).congr
        (fun N => (prefixMean_div_const (fun i => thresholdGaps z (i+j.val)) K N).symm)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at H
    rw [mul_one_div] at H
    refine H.congr (fun N => ?_)
    unfold prefixMean g
    simp only [Finset.mul_sum, thresholdGapBlock]
    exact Finset.sum_comm
  filter_upwards [hlim.eventually (Iio_mem_nhds (lt_add_of_pos_right _ hδ))] with N hN
  exact (prefixMean_mono hpoint N).trans hN.le

private theorem clean_test_mean_le {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ} {r : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hpnt : PrimeRankAsymptotic)
    (p : (Fin r → ℝ) → Prop) {B δ : ℝ} (hδ : 0 < δ)
    (h : ∀ᶠ N in atTop, prefixMean (indicator (fun j => p (primeGapBlock r j))) N ≤ B) :
    ∀ᶠ N in atTop,
      prefixMean (indicator (fun i => SimplePrimeRun a (r+1) i ∧ p (thresholdGapBlock z r i))) N ≤
        2*B+δ := by
  obtain ⟨J,hJ⟩ := clean_prefix_count_le ha hz hsc hpnt zero_lt_one p
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hJ' := (tendsto_const_nhds.div_atTop hN (a := (J : ℝ))).eventually (Iio_mem_nhds hδ)
  have htop : Tendsto (fun N : ℕ => 2 * N) atTop atTop :=
    tendsto_atTop_mono (fun j => show j ≤ 2*j by omega) tendsto_id
  filter_upwards [htop.eventually h, hJ', eventually_gt_atTop 0] with N hN' hJsmall hn
  have hceil : ⌈(1+1)*(N : ℝ)⌉₊ = 2*N := by
    rw [show (1+1)*(N : ℝ) = ((2*N : ℕ) : ℝ) by push_cast; ring, Nat.ceil_natCast]
  have hJN := hJ N
  rw [hceil] at hJN
  have hh := Nat.cast_le (α := ℝ).mpr hJN
  have hpos : (0 : ℝ) < N := Nat.cast_pos.mpr hn
  change (J : ℝ) / N < δ at hJsmall
  rw [prefixMean_indicator_eq] at hN' ⊢
  have hp := (div_le_iff₀ (show (0 : ℝ) < ((2*N : ℕ) : ℝ) by positivity)).mp hN'
  have hj := (div_lt_iff₀ hpos).mp hJsmall
  rw [div_le_iff₀ hpos]
  push_cast at hh hp
  nlinarith only [hh, hp, hj]

private def shortStart (x y : ℕ → ℝ) (m n : ℕ) (η : ℝ) (u : ℕ) : Prop :=
  AdjacentContacts x y u (u+m) ∧ AdjacentContacts x y (u+m) (u+m+n) ∧ margin x y (u+m) ≤ η

private theorem shortStart_small {a : ℕ → ℕ} {z x y : ℕ → ℝ} {γ κ : ℝ} {B m n : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hB : ClassicalCAMaxMultiplicityBound B) (hsc : CAThresholdScales a z γ)
    (hpnt : PrimeRankAsymptotic) (hslab : PrimeSlabAntiConcentration)
    (happrox : ShortFaceExpansion a z x y κ) (hm : 0 < m) (hn : 0 < n) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ N in atTop, prefixMean (indicator (shortStart x y m n η)) N < ε := by
  let r := m+n-1
  let K := 16 * (r+1 : ℕ) / ε
  have hK : 0 < K := by positivity
  have hr : r+1 = m+n := by dsimp [r]; omega
  have hKbound : (r : ℝ) / K ≤ ε/16 := by
    rw [div_le_iff₀ hK]
    have h : (r : ℝ) ≤ (r+1 : ℕ) := by exact_mod_cast Nat.le_succ r
    suffices (ε/16)*K = ((r+1 : ℕ) : ℝ) by linarith
    dsimp [K]
    field_simp [hε.ne']
  let c := ∑ j, faceWeight m n j * κ
  obtain ⟨C,hC,hsl⟩ := hslab r (by dsimp [r]; omega) K hK (faceWeight m n)
    (faceWeight_ne_zero hm hn)
  let τ := ε / (32 * (C+1))
  have hτ : 0 < τ := div_pos hε (mul_pos (by norm_num) (by linarith))
  let η := min (1/2 : ℝ) (τ^2/2)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : 2*η ≤ 1 := by have := min_le_left (1/2 : ℝ) (τ^2/2); dsimp [η]; linarith
  have hroot : Real.sqrt (2*η) ≤ τ := by
    apply Real.sqrt_le_iff.mpr ⟨hτ.le, ?_⟩
    have := min_le_right (1/2 : ℝ) (τ^2/2)
    dsimp [η]
    linarith
  have hCt : 2 * (C * Real.sqrt (2*η)) ≤ ε / 16 := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hroot hC) (by norm_num)).trans ?_
    have he : 2 * ((C+1) * τ) = ε/16 := by
      dsimp [τ]
      field_simp [show C+1 ≠ 0 by linarith]
      <;> ring
    nlinarith only [he, hτ]
  let P (g : Fin r → ℝ) := (∀ h, g h ≤ K) ∧ |faceAffine m n κ g| ≤ 2*η
  have hformula (g : Fin r → ℝ) :
      faceAffine m n κ g = (∑ j, faceWeight m n j * g j) - c := by
    simp only [faceAffine, c, mul_sub, Finset.sum_sub_distrib]
  have hprime := hsl c (2*η) (by positivity) hη1 (ε/32) (by positivity)
  have hprime' : ∀ᶠ N in atTop, prefixMean (indicator (fun j => P (primeGapBlock r j))) N ≤
      C * Real.sqrt (2*η) + ε/32 := by
    simpa only [P, hformula] using hprime
  let Miss := indicator (fun i => ¬ SimplePrimeRun a (m+n) i)
  let Tail := indicator (fun i => ∃ j, K < thresholdGapBlock z r i j)
  let Thin := indicator (fun i => SimplePrimeRun a (r+1) i ∧ P (thresholdGapBlock z r i))
  have hcover : ∀ᶠ i in atTop, indicator (shortStart x y m n η) i ≤ Miss i + (Tail i + Thin i) := by
    filter_upwards [happrox m n hm hn K hK η hη] with i hi
    have hs (h : shortStart x y m n η i) :
        (¬ SimplePrimeRun a (m+n) i) ∨ (∃ j, K < thresholdGapBlock z r i j) ∨
          (SimplePrimeRun a (r+1) i ∧ P (thresholdGapBlock z r i)) := by
      by_cases hw : SimplePrimeRun a (m+n) i
      · by_cases hb : ∀ j, thresholdGapBlock z r i j ≤ K
        · have herr := abs_le.mp (hi hw hb h.1 h.2.1)
          have hnon := margin_nonneg x y (i+m)
          exact Or.inr (Or.inr ⟨hr ▸ hw, hb, abs_le.mpr ⟨by linarith, by linarith [h.2.2]⟩⟩)
        · exact Or.inr (Or.inl (not_forall.mp hb |>.imp fun _ h => lt_of_not_ge h))
      · exact Or.inl hw
    have hsplit : indicator (fun u => (∃ j, K < thresholdGapBlock z r u j) ∨
        (SimplePrimeRun a (r+1) u ∧ P (thresholdGapBlock z r u))) i ≤ Tail i + Thin i :=
      indicator_le_or (fun h => h)
    exact (indicator_le_or hs).trans (add_le_add le_rfl hsplit)
  have hloss := eventually_prefixMean_le_of_eventually_le hcover (show 0 < ε/8 by positivity)
  refine ⟨η,hη,?_⟩
  filter_upwards [hloss, prefixMean_clean_misses_le ha hz hB hsc (m+n) (show 0 < ε/8 by positivity),
    gap_window_tail_le hz hsc r hK (show 0 < ε/8 by positivity),
    clean_test_mean_le ha hz hsc hpnt P (show 0 < ε/8 by positivity) hprime']
    with N hA hMiss hTail hThin
  simp only [prefixMean_add] at hA
  dsimp only [Miss, Tail, Thin] at hA
  linarith

private def shortEnd (x y : ℕ → ℝ) (m n : ℕ) (η : ℝ) (i : ℕ) : Prop :=
  ∃ u, u+m=i ∧ shortStart x y m n η u

private theorem shortEnd_mean_le (x y : ℕ → ℝ) (m n N : ℕ) (η : ℝ) :
    prefixMean (indicator (shortEnd x y m n η)) N ≤ prefixMean (indicator (shortStart x y m n η)) N := by
  classical
  have hh : prefixCount (shortEnd x y m n η) N ≤ prefixCount (shortStart x y m n η) N := by
    unfold prefixCount
    refine Finset.card_le_card_of_injOn (fun i : ℕ => i-m) ?_ ?_
    · intro i hi
      obtain ⟨hiN,u,hu,hs⟩ := Finset.mem_filter.mp hi
      have h : i - m = u := by omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (lt_of_le_of_lt (Nat.sub_le ..) (Finset.mem_range.mp hiN)), ?_⟩
      change shortStart x y m n η (i-m)
      rwa [h]
    · intro i hi j hj he
      obtain ⟨_,u,hu,_⟩ := Finset.mem_filter.mp hi
      obtain ⟨_,v,hv,_⟩ := Finset.mem_filter.mp hj
      change i-m=j-m at he
      omega
  simp only [prefixMean_indicator_eq]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hh) (Nat.cast_nonneg N)

private theorem small_finite_union {ι : Type*} (F : Finset ι) (P : ι → ℝ → ℕ → Prop)
    (hmono : ∀ j i η η', η ≤ η' → P j η i → P j η' i)
    (hsmall : ∀ j ∈ F, ∀ ε : ℝ, 0 < ε →
      ∃ η : ℝ, 0 < η ∧ ∀ᶠ N in atTop, prefixMean (indicator (P j η)) N < ε) :
    ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ᶠ N in atTop,
      prefixMean (indicator (fun i => ∃ j ∈ F, P j η i)) N < ε := by
  classical
  induction F using Finset.induction_on with
  | empty =>
      intro ε hε
      refine ⟨1,by norm_num,Eventually.of_forall fun N => ?_⟩
      simpa [prefixMean,indicator] using hε
  | @insert j S hj ih =>
      intro ε he
      obtain ⟨η1,hη1,h1⟩ := hsmall j (Finset.mem_insert_self ..) (ε/2) (by positivity)
      obtain ⟨η2,hη2,h2⟩ := ih (fun q hq => hsmall q (Finset.mem_insert.mpr (Or.inr hq))) (ε/2) (by positivity)
      refine ⟨min η1 η2,lt_min hη1 hη2,?_⟩
      have hpoint (i : ℕ) :
          indicator (fun i => ∃ q ∈ insert j S, P q (min η1 η2) i) i ≤
            indicator (P j η1) i + indicator (fun i => ∃ q ∈ S, P q η2 i) i := by
        apply indicator_le_or
        rintro ⟨q,hq,hP⟩
        rcases Finset.mem_insert.mp hq with rfl | hs
        · exact Or.inl (hmono _ i _ _ (min_le_left ..) hP)
        · exact Or.inr ⟨q,hs,hmono q i _ _ (min_le_right ..) hP⟩
      filter_upwards [h1,h2] with N hN1 hN2
      have h := prefixMean_mono hpoint N
      rw [prefixMean_add] at h
      linarith

private theorem shortSmall_mean_of_slab {a : ℕ → ℕ} {z x y : ℕ → ℝ} {γ κ : ℝ} {B : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hB : ClassicalCAMaxMultiplicityBound B) (hsc : CAThresholdScales a z γ)
    (hpnt : PrimeRankAsymptotic) (hslab : PrimeSlabAntiConcentration)
    (happrox : ShortFaceExpansion a z x y κ) (M : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ N in atTop, prefixMean (indicator (shortSmall x y M η)) N < ε := by
  let F := (Finset.Icc 1 M) ×ˢ (Finset.Icc 1 M)
  let P (j : ℕ × ℕ) := shortEnd x y j.1 j.2
  have hmono : ∀ j i η η', η ≤ η' → P j η i → P j η' i := by
    rintro j i η η' hη ⟨u,hu,hL,hR,hm⟩
    exact ⟨u,hu,hL,hR,hm.trans hη⟩
  have hsmall : ∀ j ∈ F, ∀ δ : ℝ, 0 < δ →
      ∃ η : ℝ, 0 < η ∧ ∀ᶠ N in atTop, prefixMean (indicator (P j η)) N < δ := by
    intro j hj δ hδ
    obtain ⟨hm,hn⟩ := Finset.mem_product.mp hj
    obtain ⟨η,hη,h⟩ := shortStart_small ha hz hB hsc hpnt hslab happrox
      (Finset.mem_Icc.mp hm).1 (Finset.mem_Icc.mp hn).1 hδ
    exact ⟨η,hη,h.mono fun N hN => (shortEnd_mean_le x y j.1 j.2 N η).trans_lt hN⟩
  obtain ⟨η,hη,h⟩ := small_finite_union F P hmono hsmall ε hε
  refine ⟨η,hη,h.mono fun N hN => (prefixMean_mono ?_ N).trans_lt hN⟩
  intro i
  apply indicator_le_of_imp
  rintro ⟨u,v,hL,hR,hm,hn,hmargin⟩
  let m := i-u
  let n := v-i
  have hm' : u+m=i := by dsimp [m]; have := hL.1; omega
  have hn' : i+n=v := by dsimp [n]; have := hR.1; omega
  have hmp : 1 ≤ m := by dsimp [m]; have := hL.1; omega
  have hnp : 1 ≤ n := by dsimp [n]; have := hR.1; omega
  exact ⟨(m,n), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hmp,hm⟩,
    Finset.mem_Icc.mpr ⟨hnp,hn⟩⟩, ⟨u,hm',by simpa only [shortStart, hm', hn'] using ⟨hL,hR,hmargin⟩⟩⟩

/-- The arithmetic transfer in Theorem 6 from the two fixed-block estimates.
It uses every genuine contact, including zero-margin contacts. -/
theorem density_zero_of_slab_and_expansion {a : ℕ → ℕ} {z x y : ℕ → ℝ} {γ κ : ℝ} {B : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hB : ClassicalCAMaxMultiplicityBound B) (hsc : CAThresholdScales a z γ)
    (hpnt : PrimeRankAsymptotic) (hx : StrictMono x)
    (hm : Tendsto (prefixMean (margin x y)) atTop (𝓝 0))
    (hslab : PrimeSlabAntiConcentration) (happrox : ShortFaceExpansion a z x y κ) :
    Tendsto (density x y) atTop (𝓝 0) :=
  density_zero_of_short_faces hx hm
    (fun M _ ε hε => shortSmall_mean_of_slab ha hz hB hsc hpnt hslab happrox M ε hε)

end
end PaperIII
