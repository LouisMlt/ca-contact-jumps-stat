import PaperIII.RHFaceLengths
import PaperIII.ArithmeticCofinality

/-! Counting completed faces through an arbitrary cutoff. At most one
additional start is the reference, which is geometrical only. -/
open CAFrequency FixedLevelFaithful Filter Set
open scoped BigOperators Topology
namespace PaperIII
noncomputable section

def fullContactCount (x y : ℕ → ℝ) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range N).filter (contact x y)).card

theorem late_half_cover_contact_count {x y : ℕ → ℝ} (N M : ℕ)
    (h : ∀ i ∈ Finset.Ico (N/2) N, ∃ l v,
      AdjacentContacts x y l v ∧ l ≤ i ∧ i < v ∧ v-l ≤ M) :
    N-N/2 ≤ (fullContactCount x y N+1)*M := by
  classical
  let G := (Finset.range N).filter (contact x y)
  let A := insert 0 G
  let I (l : ℕ) := Finset.Ico l (l+M)
  have hc : Finset.Ico (N/2) N ⊆ A.biUnion I := by
    intro i hi
    obtain ⟨l,v,hf,hli,hiv,hL⟩ := h i hi
    have hlN := hli.trans_lt (Finset.mem_Ico.mp hi).2
    have hmem : l ∈ A := by
      by_cases hl : l = 0
      · simp [A,hl]
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr hlN,Nat.pos_of_ne_zero hl,hf.2.1⟩ : l ∈ G)
    exact Finset.mem_biUnion.mpr ⟨l,hmem,Finset.mem_Ico.mpr ⟨hli,by have := hf.1; omega⟩⟩
  have H := (Finset.card_le_card hc).trans Finset.card_biUnion_le
  have hI (l : ℕ) : (I l).card = M := by simp [I,Nat.card_Ico]
  simp only [Nat.card_Ico,hI,Finset.sum_const,nsmul_eq_mul] at H
  exact H.trans (Nat.mul_le_mul_right _ (Finset.card_insert_le _ _))

/-- Including the reference gives a consecutive-face enumeration whenever
the nonreference hull is cofinal. -/
theorem exists_complete_face_enumeration {x y : ℕ → ℝ} (hx : StrictMono x) (hy : StrictMono y)
    (hcof : ∀ N, ∃ i > N, contact x y i) :
    ∃ c : ℕ → ℕ, StrictMono c ∧ c 0 = 0 ∧
      (∀ j, AdjacentContacts x y (c j) (c (j+1))) ∧
      (∀ i, IsContact x y i ↔ ∃ j, c j = i) := by
  classical
  obtain ⟨v,hv,hv'⟩ := hcof 0
  have hb := rightSecants_bddAbove_of_contact hx hv'.2 0
  have h0 : IsContact x y 0 := by
    refine ⟨_,(supports_iff_secants hx _ _).mpr ⟨(rightSecantSup_pos hx hy hb).le,?_⟩⟩
    exact ⟨fun _ hi => (Nat.not_lt_zero _ hi).elim,fun j hj => le_csSup hb ⟨j,hj,rfl⟩⟩
  let P (i : ℕ) := IsContact x y i
  have hInf : (Set.ofPred P).Infinite := Set.infinite_of_not_bddAbove (not_bddAbove_iff.mpr (fun N => by
    obtain ⟨i,hi,hi'⟩ := hcof N
    exact ⟨i,hi'.2,hi⟩))
  let c := Nat.nth P
  have hc := Nat.nth_strictMono hInf
  have he (i : ℕ) : IsContact x y i ↔ ∃ j, c j = i := by
    change i ∈ Set.ofPred P ↔ i ∈ Set.range c
    rw [Nat.range_nth_of_infinite hInf]
  obtain ⟨j,hj⟩ := (he 0).mp h0
  have hc0 : c 0 = 0 := by
    have H : c 0 ≤ c j := hc.monotone (Nat.zero_le j)
    rw [hj] at H
    exact Nat.le_zero.mp H
  refine ⟨c,hc,hc0,fun j => ⟨hc (Nat.lt_succ_self j),?_,?_,?_⟩,he⟩
  · exact (he _).mpr ⟨j,rfl⟩
  · exact (he _).mpr ⟨j+1,rfl⟩
  · intro i hli hir hi
    obtain ⟨m,rfl⟩ := (he i).mp hi
    have h₁ := hc.lt_iff_lt.mp hli
    have h₂ := hc.lt_iff_lt.mp hir
    omega

/-- Only the classical index profile is used to bound the log-threshold
span of an upper half prefix. -/
theorem ca_logThreshold_upper_half_bound {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ}
    (hsc : CAThresholdScales a z γ) :
    ∀ᶠ N in atTop, ∀ i, N/2 ≤ i → i ≤ N → Real.log (z N)-Real.log (z i) ≤ 4 := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (hsc.threshold.eventually
    (Metric.ball_mem_nhds _ (show (0 : ℝ) < 1 by norm_num)))
  filter_upwards [eventually_ge_atTop (2*J)] with N hN
  intro i hi hi'
  have hiJ : J ≤ i := by omega
  have hNj : J ≤ N := by omega
  have hLi : 0 < caIndexLog i := Real.log_pos (by linarith only [Nat.cast_nonneg (α := ℝ) i])
  have hLN : 0 < caIndexLog N := Real.log_pos (by linarith only [Nat.cast_nonneg (α := ℝ) N])
  have hidx : caIndexLog N-caIndexLog i ≤ Real.log 2 := by
    have H : (N : ℝ)+2 ≤ 2*((i : ℝ)+2) := by exact_mod_cast (show N+2 ≤ 2*(i+2) by omega)
    have h := Real.log_le_log (by positivity : 0 < (N : ℝ)+2) H
    rw [Real.log_mul (by norm_num) (by positivity)] at h
    change Real.log ((N : ℝ)+2)-Real.log ((i : ℝ)+2) ≤ _
    linarith only [h]
  have hmin : Real.log 2 ≤ caIndexLog i := Real.log_le_log (by norm_num)
    (by linarith only [Nat.cast_nonneg (α := ℝ) i])
  have hidx' : Real.log (caIndexLog N)-Real.log (caIndexLog i) ≤ Real.log 2 := by
    have h := Real.log_le_log hLN (show caIndexLog N ≤ 2*caIndexLog i by linarith only [hidx,hmin])
    rw [Real.log_mul (by norm_num) hLi.ne'] at h
    linarith only [h]
  have h₁ := hJ N hNj
  have h₂ := hJ i hiJ
  simp only [Real.dist_eq,sub_zero,abs_lt] at h₁ h₂
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith only [h]
  linarith only [h₁.2,h₂.1,hidx,hidx',hlog2]


private theorem tendsto_sqrt_div_log_cube :
    Tendsto (fun x : ℝ => Real.sqrt x/(Real.log x)^3) atTop atTop := by
  have H : Tendsto (fun x : ℝ => (Real.log x)^3/Real.sqrt x) atTop (𝓝 0) := by
    simpa only [Real.rpow_ofNat,← Real.sqrt_eq_rpow] using
      (isLittleO_log_rpow_rpow_atTop 3 (by norm_num : (0 : ℝ) < 1/2)).tendsto_div_nhds_zero
  have H' : Tendsto (fun x : ℝ => (Real.log x)^3/Real.sqrt x) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨H,?_⟩
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_pos (pow_pos (Real.log_pos hx) _) (Real.sqrt_pos.mpr (zero_lt_one.trans hx))
  exact H'.inv_tendsto_nhdsGT_zero.congr (fun _ => inv_div ..)

theorem ca_arithmetic_RH_contact_count_lower {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ}
    {k B : ℕ} {f : ℝ → ℝ} (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hB : ClassicalCAMaxMultiplicityBound B)
    (hpnt : PrimeCountingAsymptotic) (hk : 0 < k)
    (hfamily : (∃ b β : ℝ, 0 < b ∧ 0 < β ∧ β < 1 ∧ f = arithmeticPower b β) ∨
      ∃ b η : ℝ, 0 < b ∧ 1 < η ∧ f = arithmeticLogPower b η)
    (hquant : CAQuantitativeLogScales a z γ rhCAError) (hcount : RHPrimeCountingError) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N in atTop,
      c*(Real.sqrt (z N)*slopeEnvelopeDecay f k (Real.log (z N))/(Real.log (z N))^2) ≤
        (fullContactCount (abscissa f a) (caY k a) N : ℝ) := by
  let x := abscissa f a
  let y := caY k a
  let U (i : ℕ) := Real.log (z i)
  let d := slopeEnvelopeDecay f k
  let Q (i : ℕ) := Real.sqrt (z i)*U i
  have hu (i : ℕ) : 0 < U i := Real.log_pos (hz.2.1 i)
  have hz0 (i : ℕ) : 0 < z i := zero_lt_one.trans (hz.2.1 i)
  have hU : Monotone U := fun i j h => Real.log_le_log (hz0 i) (hz.1 h)
  have hQ : Monotone Q := fun i j h => mul_le_mul (Real.sqrt_le_sqrt (hz.1 h)) (hU h)
    (hu i).le (Real.sqrt_nonneg _)
  have ⟨hf,hcof⟩ : Regular f ∧ ∀ N, ∃ i > N, contact x y i := by
    rcases hfamily with ⟨b,β,hb,hβ,hβ',rfl⟩ | ⟨b,η,hb,hη,rfl⟩
    · exact ⟨arithmeticPower_regular hb hβ,
        (ca_arithmetic_families_cofinal ha hsc hk hb hβ hβ' (show (1 : ℝ) < 2 by norm_num)).1⟩
    · exact ⟨arithmeticLogPower_regular hb (zero_lt_one.trans hη),
        (ca_arithmetic_families_cofinal ha hsc hk hb (by norm_num : (0 : ℝ) < 1/2)
          (by norm_num) hη).2⟩
  obtain ⟨c,hc,hc0,hface,_⟩ := exists_complete_face_enumeration (abscissa_strict ha hf)
    (caY_strictMono ha hk) hcof
  obtain ⟨D,hD,hL⟩ := ca_arithmetic_RH_face_length ha hz hsc hB hpnt hk hfamily hquant hcount
  obtain ⟨A,hA,hcomp⟩ := arithmetic_envelope_decay_upper_compare k hfamily
  obtain ⟨_,hloc⟩ := ca_arithmetic_face_locality ha hz hsc hk hfamily (Or.inr rfl) hquant
  obtain ⟨b,hb,T,hT,hdecay⟩ : ∃ b : ℝ, 0 < b ∧ ∃ T : ℝ, 7 ≤ T ∧ ∀ u ≥ T, b/u ≤ d u := by
    rcases hfamily with ⟨p,β,hp,hβ,_,rfl⟩ | ⟨p,η,hp,hη,rfl⟩
    · obtain ⟨b,hb,T,hT,h⟩ := arithmeticPower_decay_control hp hβ k
      exact ⟨b,hb,T,hT,fun u hu => (h u hu).1⟩
    · obtain ⟨b,hb,T,hT,h⟩ := arithmeticLogPower_decay_control hp hη k
      exact ⟨b,hb,T,(by norm_num : (7 : ℝ) ≤ 8).trans hT,fun u hu => (h u hu).1⟩
  have hdlim : Tendsto d atTop (𝓝 0) := by
    rcases hfamily with ⟨b,β,hb,hβ,hβ',rfl⟩ | ⟨b,η,hb,hη,rfl⟩
    · exact tendsto_arithmeticPower_envelope_decay_zero hb hβ hβ' k
    · exact tendsto_arithmeticLogPower_envelope_decay_zero hb hη k
  let W (N : ℕ) := Real.sqrt (z N)*d (U N)/(U N)^2
  have htop : Tendsto W atTop atTop := by
    apply tendsto_atTop_mono' atTop _ ((tendsto_sqrt_div_log_cube.comp
      (tendsto_threshold_atTop hz hsc)).const_mul_atTop hb)
    filter_upwards [(tendsto_logThreshold_atTop hsc).eventually_ge_atTop T] with i hi
    change b*(Real.sqrt (z i)/(U i)^3) ≤ W i
    have H := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hdecay (U i) hi) (Real.sqrt_nonneg (z i))) (sq_nonneg (U i))
    refine le_trans ?_ H
    field_simp [(hu i).ne']
    exact le_rfl
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (hL.and ((hloc 1 zero_lt_one).and
    ((tendsto_logThreshold_atTop hsc).eventually (hcomp.and (eventually_ge_atTop T)))))
  let K := D*A+1
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨1/(8*K),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2*c J),ca_logThreshold_upper_half_bound hsc,
    (ca_threshold_index_asymptotic_of_threshold_scales hz.2.1 hsc).eventually
      (Iio_mem_nhds (show (1 : ℝ) < 2 by norm_num)),
    (tendsto_logThreshold_atTop hsc).eventually_ge_atTop T,
    (tendsto_logThreshold_atTop hsc).eventually (hdlim.eventually (Iio_mem_nhds zero_lt_one)),
    (tendsto_threshold_atTop hz hsc).eventually_ge_atTop 2,htop.eventually_ge_atTop (8*K),
    eventually_ge_atTop (1 : ℕ)] with N hNJ hhalf hidx hdN hdN' hzN hW hN
  let u := U N
  let R := Q N/d u
  have hd0 : 0 < d u := (div_pos hb (hu N)).trans_le (hdecay u hdN)
  have hd1 : d u ≤ 1 := (show d u < 1 from hdN').le
  have hz1 : 1 ≤ z N := (by norm_num : (1 : ℝ) ≤ 2).trans hzN
  have hQ1 : 1 ≤ Q N := one_le_mul_of_one_le_of_one_le
    ((Real.le_sqrt zero_le_one (hz0 N).le).mpr (by simpa only [one_pow] using hz1))
    ((by norm_num : (1 : ℝ) ≤ 7).trans (hT.trans hdN))
  have hR : 1 ≤ R := (le_div_iff₀ hd0).mpr (by simpa using hd1.trans hQ1)
  let M := ⌊D*A*R⌋₊+1
  have hcover : ∀ i ∈ Finset.Ico (N/2) N, ∃ l v,
      AdjacentContacts x y l v ∧ l ≤ i ∧ i < v ∧ v-l ≤ M := by
    intro i hi
    obtain ⟨hleft,hright⟩ := Finset.mem_Ico.mp hi
    obtain ⟨j,hji,hij⟩ := index_in_contact_gap hc (show c 0 ≤ i by simp [hc0])
    let l := c j
    let v := c (j+1)
    have hJj : J ≤ j := by
      by_contra! h
      have hh := hc.monotone (Nat.succ_le_of_lt h)
      exact (not_lt_of_ge (hh.trans (show c J ≤ i by omega))) hij
    have hlJ : J ≤ l := hJj.trans hc.le_apply
    obtain ⟨hL,hLoc,hcmp,hT'⟩ := hJ l hlJ
    have hil : U i ≤ U l+1 := by
      have hv : z (v-1) ≤ 2*z l := by
        have h := (div_le_iff₀ (hz0 l)).mp (hLoc _ (hface j))
        linarith only [h]
      have h := Real.log_le_log (hz0 i) ((hz.1 (show i ≤ v-1 by omega)).trans hv)
      rw [Real.log_mul (by norm_num) (hz0 l).ne'] at h
      have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      change Real.log (z i) ≤ Real.log (z l)+1
      linarith only [h,h2]
    have hU2 : U N ≤ 2*U l := by
      have h₁ := hhalf i hleft hright.le
      change U N-U i ≤ 4 at h₁
      have h₂ : 7 ≤ U l := hT.trans hT'
      linarith only [h₁,h₂,hil]
    have hlN : l ≤ N := hji.trans hright.le
    have hdl : 0 < d (U l) := (div_pos hb (hu l)).trans_le (hdecay _ hT')
    have hdl' : d u ≤ A*d (U l) := hcmp (U N) (hU hlN) hU2
    have hratio : Q l/d (U l) ≤ A*R := by
      change Q l/d (U l) ≤ A*(Q N/d u)
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ hdl hd0).mpr
      exact (mul_le_mul (hQ hlN) hdl' hd0.le (by positivity [Real.sqrt_nonneg (z N),(hu N).le])).trans_eq (by ring)
    have H₀ : ((v-l : ℕ) : ℝ) ≤ D*Q l/d (U l) := hL v (hface j)
    have H : ((v-l : ℕ) : ℝ) ≤ D*A*R := by
      rw [mul_div_assoc] at H₀
      exact H₀.trans ((mul_le_mul_of_nonneg_left hratio hD).trans_eq (mul_assoc D A R).symm)
    exact ⟨l,v,hface j,hji,hij,((Nat.le_floor_iff (by positivity)).mpr H).trans (Nat.le_succ _)⟩
  have hC := late_half_cover_contact_count N M hcover
  have hM : (M : ℝ) ≤ K*R := by
    have hh := Nat.floor_le (show 0 ≤ D*A*R by positivity)
    dsimp [M,K]
    push_cast
    linarith only [hh,hR,show (D*A+1)*R = D*A*R+R by ring]
  let C := (fullContactCount x y N : ℝ)
  have hC0 : 0 ≤ C := Nat.cast_nonneg _
  have hn : (N : ℝ)/2 ≤ ((N-N/2 : ℕ) : ℝ) := by
    have hh : 2*(N-N/2) ≥ N := by omega
    have hh' := (Nat.cast_le (α := ℝ)).mpr hh
    push_cast at hh'
    linarith only [hh']
  have hc' : (N : ℝ)/2 ≤ (C+1)*(K*R) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hC
    push_cast at h
    exact hn.trans (h.trans (mul_le_mul_of_nonneg_left hM (by positivity)))
  have hidx' : z N/u ≤ 2*(N : ℝ) :=
    ((div_lt_iff₀ (Nat.cast_pos.mpr hN)).mp hidx).le
  have H : z N/u ≤ 4*(C+1)*K*R := by linarith only [hidx',hc',show 4*(C+1)*K*R = 4*((C+1)*(K*R)) by ring]
  have hQR : 0 < Q N := zero_lt_one.trans_le hQ1
  have HE : W N ≤ 4*K*(C+1) := by
    have H' := mul_le_mul_of_nonneg_right H (div_nonneg hd0.le hQR.le)
    have he : z N/u*(d u/Q N) = W N := by
      change z N/u*(d u/(Real.sqrt (z N)*u)) = Real.sqrt (z N)*d u/u^2
      field_simp [(hu N).ne',(Real.sqrt_pos.mpr (hz0 N)).ne']
      rw [Real.sq_sqrt (hz0 N).le]
    have he' : 4*(C+1)*K*R*(d u/Q N) = 4*K*(C+1) := by
      dsimp only [R]
      field_simp [hd0.ne',hQR.ne']
    rwa [he,he'] at H'
  have Hfin : W N ≤ 8*K*C := by
    linarith only [HE,hW,show 4*K*(C+1)=4*K*C+4*K by ring]
  change 1/(8*K)*W N ≤ C
  rw [one_div,mul_comm,← div_eq_mul_inv]
  exact (div_le_iff₀ (by positivity : 0 < 8*K)).mpr (Hfin.trans_eq (by ring))

end
end PaperIII
