import PaperIII.CleanExpansion
import PaperIII.TieExclusion
import CAFrequency.CAClusterTransfer

/-! Theorem 2. Positive curvature makes sufficiently narrow clean prime
clusters into strictly rising blocks of elementary slopes. -/
open Filter CAFrequency FixedLevelFaithful
open scoped BigOperators Topology
namespace PaperIII
noncomputable section

private theorem narrow_clean_frequency {a : ℕ → ℕ} {z : ℕ → ℝ} {γ w W : ℝ} {m P : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hm : 0 < m) (hw : 0 < w) (hwW : w < W)
    (hwin : ∀ w : ℝ, 0 < w → w < W → PositiveLowerFrequency
      (fun n => (primeLogWindow w n).card = m)) :
    PositiveLowerFrequency (NarrowCleanBlock a m P w) := by
  obtain ⟨P₀,hcount⟩ := cleanWindowAccounting_of_threshold_scales ha hz hsc hm P hw
  have hstart := positiveFrequency_remove_negligible (hwin w hw hwW)
    (spoiled_log_window_starts_negligible (max P P₀) hw.le)
  exact positiveFrequency_of_windowAnchorCounting
    (positiveFrequency_mono (fun _ h => ⟨h.1,not_not.mp h.2⟩) hstart) hcount

private theorem block_fresh_step {a : ℕ → ℕ} {m i : ℕ} (p : Fin m → ℕ) (hp : StrictMono p)
    (hprime : ∀ r, Nat.Prime (p r)) (hnew : ∀ r, ¬p r ∣ a i)
    (hstep : ∀ r : Fin m, a (i + (r.val+1)) = a (i+r.val) * p r) (r : Fin m) :
    FreshPrimeEdge a (i+r.val) (p r) := by
  have habsent (s : ℕ) (hs : s ≤ r.val) : ¬p r ∣ a (i+s) := by
    induction s with
    | zero => simpa only [Nat.add_zero] using hnew r
    | succ s ih =>
      let t : Fin m := ⟨s,by omega⟩
      rw [hstep t]
      intro h
      rcases (hprime r).dvd_mul.mp h with h | h
      · exact ih (by omega) h
      · exact (not_le_of_gt (hp (show t < r from Nat.lt_of_succ_le hs)))
          (Nat.le_of_dvd (hprime t).pos h)
  exact ⟨hprime r,habsent _ le_rfl,by simpa only [Nat.add_assoc] using hstep r⟩

private theorem eventually_fresh_pair_rises {a : ℕ → ℕ} {z : ℕ → ℝ}
    {γ κ w : ℝ} {k : ℕ} {f : ℝ → ℝ} (ha : CATailEnumeration a)
    (hz : SharedThresholdCoordinates a z) (hsc : CAThresholdScales a z γ)
    (hk : 0 < k) (hf : Regular f) (hc : Tendsto (curvature f) atTop (𝓝 κ))
    (hw : 0 < w) (hκ : w ≤ κ/4) :
    ∀ᶠ i in atTop, ((∃ p, FreshPrimeEdge a i p) ∧ ∃ q, FreshPrimeEdge a (i+1) q) →
      thresholdGaps z i ≤ w →
      edgeSlope (abscissa f a) (caY k a) i < edgeSlope (abscissa f a) (caY k a) (i+1) := by
  have hκ0 : 0 < κ := by linarith
  filter_upwards [ca_fresh_pair_expansion_uniform ha hz hsc hk hf hc hw
    (show 0 < κ/4 by positivity),
    (hc.comp (tendsto_threshold_atTop hz hsc)).eventually
      (Ioi_mem_nhds (show 3*κ/4 < κ by linarith))] with i happrox hcurv hpair hgap
  let s := edgeSlope (abscissa f a) (caY k a)
  change 3*κ/4 < curvature f (z i) at hcurv
  have h := (abs_le.mp (happrox hpair hgap)).1
  have hlog : 0 < Real.log (s (i+1) / s i) := by
    apply pos_of_mul_pos_right _ (div_nonneg (zero_lt_one.trans (hz.2.1 i)).le
      (Real.log_pos (hz.2.1 i)).le)
    change 0 < z i / Real.log (z i) * Real.log (s (i+1) / s i)
    linarith only [h,hgap,hcurv,hκ,hκ0]
  have hs : 0 < s i := secant_pos (abscissa_strict ha hf) (caY_strictMono ha hk) (Nat.lt_succ_self _)
  have hs' : 0 < s (i+1) :=
    secant_pos (abscissa_strict ha hf) (caY_strictMono ha hk) (Nat.lt_succ_self _)
  have h := (Real.log_pos_iff (div_pos hs' hs).le).mp hlog
  simpa only [one_mul] using (lt_div_iff₀ hs).mp h

/-- Every fixed order of sufficiently narrow fresh-prime blocks is present
with positive lower frequency. The lower cutoff on all primes is arbitrary. -/
theorem ca_positive_rising_blocks {a : ℕ → ℕ} {z : ℕ → ℝ} {γ κ : ℝ} {k m : ℕ}
    {f : ℝ → ℝ} (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hk : 0 < k) (hm : 0 < m) (hf : Regular f)
    (hκ : 0 < κ) (hc : Tendsto (curvature f) atTop (𝓝 κ)) (hwin : MastrostefanoInput) :
    ∃ w : ℝ, 0 < w ∧ ∀ P : ℕ, PositiveLowerFrequency (fun i =>
      NarrowCleanBlock a m P w i ∧ ∀ j, i ≤ j → j+1 < i+m →
        edgeSlope (abscissa f a) (caY k a) j < edgeSlope (abscissa f a) (caY k a) (j+1)) := by
  obtain ⟨W,hW,hwindow⟩ := hwin m
  let w := min (W/2) (κ/4)
  have hw : 0 < w := lt_min (by positivity) (by positivity)
  have hwW : w < W := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨I,hI⟩ := eventually_atTop.mp
    (eventually_fresh_pair_rises ha hz hsc hk hf hc hw (min_le_right _ _))
  refine ⟨w,hw,fun P => ?_⟩
  let P' := max P (⌈z I⌉₊+1)
  apply positiveFrequency_mono _ (narrow_clean_frequency (P := P') ha hz hsc hm hw hwW hwindow)
  rintro i ⟨p,hp,hprime,hcut,hnew,hstep,hclose⟩
  refine ⟨⟨p,hp,hprime,fun r => (le_max_left ..).trans (hcut r),hnew,hstep,hclose⟩,?_⟩
  have hstep' := block_fresh_step p hp hprime hnew hstep
  let r₀ : Fin m := ⟨0,hm⟩
  have hz0 : z i = p r₀ := threshold_eq_prime_of_freshPrimeEdge ha hz
    (by simpa only [r₀, Nat.add_zero] using hstep' r₀)
  have hi : I ≤ i := by
    by_contra! h
    have hb : (⌈z I⌉₊ : ℝ) + 1 ≤ (p r₀ : ℝ) := by
      exact_mod_cast (le_max_right P (⌈z I⌉₊+1)).trans (hcut r₀)
    linarith only [hb,hz0,hz.1 h.le,Nat.le_ceil (z I)]
  intro j hj hj'
  let r : Fin m := ⟨j-i,by omega⟩
  let t : Fin m := ⟨j-i+1,by omega⟩
  have hr : i+r.val = j := by dsimp [r]; omega
  have ht : i+t.val = j+1 := by dsimp [t]; omega
  have hpj := hstep' r
  have hqj := hstep' t
  rw [hr] at hpj
  rw [ht] at hqj
  apply hI j (hi.trans hj) ⟨⟨p r,hpj⟩,⟨p t,hqj⟩⟩
  unfold thresholdGaps
  rw [threshold_eq_prime_of_freshPrimeEdge ha hz hpj,
    threshold_eq_prime_of_freshPrimeEdge ha hz hqj]
  exact (div_le_iff₀ (Real.log_pos (by exact_mod_cast (hprime r).one_lt))).mpr
    (hclose r t rfl)

private theorem exists_of_positive_frequency {p : ℕ → Prop} (hp : PositiveLowerFrequency p) :
    ∃ i, p i := by
  classical
  obtain ⟨d,hd,h⟩ := hp
  obtain ⟨N,hN,hN0⟩ := (h.and (eventually_gt_atTop (0 : ℕ))).exists
  have hcard : 0 < prefixCount p N := by
    exact_mod_cast (mul_pos hd (show (0 : ℝ) < N by exact_mod_cast hN0)).trans_le hN
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hcard
  exact ⟨i,(Finset.mem_filter.mp hi).2⟩

/-- Every cofinal selected subset is eventually a divisibility chain and
has arbitrarily large prime-factor jumps in each tail of its enumeration. -/
theorem ca_positive_curvature_unbounded_jumps {a c : ℕ → ℕ} {z : ℕ → ℝ} {γ κ : ℝ}
    {k : ℕ} {f : ℝ → ℝ} (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hk : 0 < k) (hf : Regular f)
    (hκ : 0 < κ) (hc : Tendsto (curvature f) atTop (𝓝 κ)) (hwin : MastrostefanoInput)
    (hmono : StrictMono c) (hcontact : ∀ j, contact (abscissa f a) (caY k a) (c j)) :
    (∀ᶠ j in atTop, a (c j) ∣ a (c (j+1))) ∧
      ∀ J M : ℕ, ∃ j ≥ J, M ≤ omega (a (c (j+1)) / a (c j)) := by
  classical
  obtain ⟨T,hT⟩ := ConcaveOn_ca_tail_of_curvature_pos hf hκ hc
  obtain ⟨I,hI⟩ := eventually_atTop.mp (eventually_contact_unique ha hz hk hT)
  have hu (j : ℕ) (hj : I ≤ j) : ∃ ε, UniqueCAMax ε (a (c j)) :=
    hI _ (hj.trans hmono.le_apply) (hcontact j)
  have hdiv (j : ℕ) (hj : I ≤ j) : a (c j) ∣ a (c (j+1)) :=
    unique_ca_divisibility (hu j hj) (hu (j+1) (by omega))
      (ha.strictMono.monotone (hmono.monotone (Nat.le_succ j)))
  refine ⟨eventually_atTop.mpr ⟨I,hdiv⟩,?_⟩
  intro J M
  let m := max M 1
  let L := max J I
  let P := ⌈z (c L)⌉₊+1
  obtain ⟨w,_,hblocks⟩ := ca_positive_rising_blocks ha hz hsc hk
    (show 0 < m by dsimp [m]; omega) hf hκ hc hwin
  obtain ⟨i,⟨p,hp,hprime,hcut,hnew,hstep,_⟩,hrise⟩ := exists_of_positive_frequency (hblocks P)
  have hm : 0 < m := by dsimp [m]; omega
  have hz0 : z i = p ⟨0,hm⟩ := threshold_eq_prime_of_freshPrimeEdge ha hz
    (by simpa only [Nat.add_zero] using block_fresh_step p hp hprime hnew hstep ⟨0,hm⟩)
  have hi : c L ≤ i := by
    by_contra! h
    have hb : (⌈z (c L)⌉₊ : ℝ)+1 ≤ (p ⟨0,hm⟩ : ℝ) := by exact_mod_cast hcut ⟨0,hm⟩
    linarith only [hb,hz0,hz.1 h.le,Nat.le_ceil (z (c L))]
  obtain ⟨j,hj₁,hj₂,hj₃⟩ := covers_rising_block (abscissa_strict ha hf) hmono
    (fun j => (hcontact j).2) ((hmono.monotone (Nat.zero_le L)).trans hi) hrise
  have hLj : L ≤ j := by
    by_contra! h
    exact hj₂.not_ge ((hmono.monotone (Nat.succ_le_of_lt h)).trans hi)
  have hIj : I ≤ j := (le_max_right ..).trans hLj
  refine ⟨j,(le_max_left ..).trans hLj,?_⟩
  have huj := hu j hIj
  have hvj := hu (j+1) (by omega)
  have hleft := unique_left_ca_divisibility huj (tail_state_allowed ha i).1 (ha.strictMono.monotone hj₁)
  have hright := unique_right_ca_divisibility (tail_state_allowed ha (i+m)).1 hvj
    (ha.strictMono.monotone hj₃)
  have hstepDiv {s t : ℕ} (hs : s ≤ t) (ht : t ≤ m) : a (i+s) ∣ a (i+t) := by
    induction t, hs using Nat.le_induction with
    | base => exact dvd_refl _
    | succ t ht' ih =>
      rw [hstep ⟨t,by omega⟩]
      exact (ih (by omega)).trans (dvd_mul_right _ _)
  have hne : a (c (j+1)) / a (c j) ≠ 0 :=
    (Nat.div_pos (ha.strictMono.monotone (hmono.monotone (Nat.le_succ j))) huj.choose_spec.1.1).ne'
  calc
    M ≤ (Finset.univ.image p).card := by
      rw [Finset.card_image_of_injective _ hp.injective,Finset.card_univ,Fintype.card_fin]
      exact le_max_left M 1
    _ ≤ _ := by
      apply prime_set_card_le_omega hne
      intro q hq
      obtain ⟨r,_,rfl⟩ := Finset.mem_image.mp hq
      have hqr : p r ∣ a (i+(r.val+1)) := by rw [hstep]; exact dvd_mul_left _ _
      exact ⟨hprime r, fresh_prime_dvd_exact_quotient (hdiv j hIj) (hprime r)
        ((hqr.trans (hstepDiv (by omega) le_rfl)).trans hright)
        (fun h => hnew r (h.trans hleft))⟩

/-- The two-edge clusters give a strict upper density bound for the full
hull, with the reference kept for comparisons. -/
theorem ca_positive_curvature_density_upper_strict {a : ℕ → ℕ} {z : ℕ → ℝ}
    {γ κ : ℝ} {k : ℕ} {f : ℝ → ℝ} (ha : CATailEnumeration a)
    (hz : SharedThresholdCoordinates a z) (hsc : CAThresholdScales a z γ)
    (hk : 0 < k) (hf : Regular f) (hκ : 0 < κ) (hc : Tendsto (curvature f) atTop (𝓝 κ))
    (hwin : MastrostefanoInput) :
    ∃ d : ℝ, 0 < d ∧ limsup (density (abscissa f a) (caY k a)) atTop ≤ 1 - d := by
  classical
  let p := contact (abscissa f a) (caY k a)
  obtain ⟨w,_,hblocks⟩ := ca_positive_rising_blocks ha hz hsc hk
    (show 0 < 2 by omega) hf hκ hc hwin
  have h := positiveFrequency_mono (q := fun i => ¬p (i+1)) (fun i h hi =>
    not_contact_of_increasing_slopes (abscissa_strict ha hf) (h.2 i le_rfl (by omega)) hi.2)
    (hblocks 0)
  obtain ⟨d,hd,hn⟩ := h
  refine ⟨d/2,by positivity,limsup_le_of_le
    (isCoboundedUnder_le_of_eventually_le atTop
      (Eventually.of_forall fun N => show 0 ≤ prefixMean (indicator p) N from
        mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => indicator_nonneg p i))) ?_⟩
  have ht : Tendsto (fun N : ℕ => N-1) atTop atTop := by
    refine tendsto_atTop.mpr fun K => ?_
    filter_upwards [eventually_ge_atTop (K+1)] with n h
    omega
  filter_upwards [ht.eventually hn, eventually_ge_atTop (2 : ℕ)] with N hb hN2
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : 1 ≤ N := by omega
  have hz : ¬p 0 := fun h => Nat.lt_irrefl _ h.1
  have hshift : (∑ i ∈ Finset.range N, indicator p i) =
      ∑ i ∈ Finset.range (N-1), indicator p (i+1) := by
    calc
      _ = ∑ i ∈ Finset.range (N-1+1), indicator p i := by rw [Nat.sub_add_cancel hN1]
      _ = _ := by rw [Finset.sum_range_succ', show indicator p 0 = 0 by simp [indicator,hz], add_zero]
  have hsum : (∑ i ∈ Finset.range (N-1), indicator (fun i => ¬p (i+1)) i) +
      (∑ i ∈ Finset.range N, indicator p i) = ((N-1 : ℕ) : ℝ) := by
    rw [hshift, ← Finset.sum_add_distrib]
    calc
      _ = ∑ _ ∈ Finset.range (N-1), (1 : ℝ) := by
        apply Finset.sum_congr rfl
        intro i _
        by_cases hi : p (i+1) <;> simp [indicator, hi]
      _ = _ := by simp
  change d * ((N-1 : ℕ) : ℝ) ≤ (prefixCount (fun i => ¬p (i+1)) (N-1) : ℝ) at hb
  rw [prefixCount_eq_mass, intervalMass, Nat.Ico_zero_eq_range] at hb
  change prefixMean (indicator p) N ≤ 1 - d/2
  rw [prefixMean, ← div_eq_inv_mul]
  apply (div_le_iff₀ hN0).mpr
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  rw [Nat.cast_sub hN1, Nat.cast_one] at hsum hb
  nlinarith only [hsum,hb,mul_nonneg hd.le (show 0 ≤ (N : ℝ)/2-1 by linarith)]

end
end PaperIII
