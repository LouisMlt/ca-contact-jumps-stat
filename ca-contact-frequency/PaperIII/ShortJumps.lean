import PaperIII.CleanExpansion
import PaperIII.TieExclusion
import CAFrequency.CAFaceDiscrepancy
import CAFrequency.PrimeWindowAsymptotics
import Mathlib.Data.Nat.Squarefree

/-! The bounded-jump assertion of Lemma 3. Count all numerical states
of each tied level and apply threshold separation to exclude repetitions. -/
open Filter CAFrequency FixedLevelFaithful
open scoped BigOperators Topology
namespace PaperIII
noncomputable section

private theorem inv_add_one_le_log {s : ℝ} (hs : 0 < s) :
    1/(s+1) ≤ Real.log (1+1/s) := by
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr (show 0 < 1+1/s by positivity))
  rw [Real.log_inv] at hl
  have h : 1 - (1+1/s)⁻¹ = 1/(s+1) := by
    field_simp [hs.ne',show s+1 ≠ 0 by positivity]
    ring
  linarith only [hl,h]

theorem criticalValue_succ_le_three_quarters {p b : ℕ} (hp : Nat.Prime p) (hb : 1 ≤ b) :
    criticalValue p (b+1) ≤ (3/4 : ℝ)*criticalValue p b := by
  let S := primePowerSum p b
  let T := primePowerSum p (b+1)
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hS : 2 ≤ S := hp2.trans (by
    unfold S primePowerSum
    have hs : (p : ℝ)^(0+1 : ℕ) ≤ ∑ j ∈ Finset.range b, (p : ℝ)^(j+1) :=
      Finset.single_le_sum (s := Finset.range b) (f := fun j => (p : ℝ)^(j+1))
        (fun j _ => (pow_pos hp0 _).le) (Finset.mem_range.mpr hb)
    simpa using hs)
  have hS0 : 0 < S := by linarith
  have he : T = p+p*S := by
    unfold T S primePowerSum
    rw [Finset.sum_range_succ']
    simp only [zero_add,pow_one,pow_succ (p : ℝ) (_+1), ← Finset.sum_mul]
    ring
  have hT : 2*S ≤ T := by nlinarith only [he,mul_le_mul_of_nonneg_right hp2 hS0.le,hp0]
  have hT0 : 0 < T := by linarith
  have h₁ := Real.log_le_sub_one_of_pos (show 0 < 1+1/T by positivity)
  have h₂ : 1/(2*S) ≤ (3/4 : ℝ)/(S+1) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [hS]
  have h₃ := one_div_le_one_div_of_le (show 0 < 2*S by positivity) hT
  have h₄ := mul_le_mul_of_nonneg_left (inv_add_one_le_log hS0)
    (by norm_num : (0 : ℝ) ≤ 3/4)
  have hlog : Real.log (1+1/T) ≤ (3/4 : ℝ)*Real.log (1+1/S) := by
    have h₁' : Real.log (1+1/T) ≤ 1/T := h₁.trans_eq (by ring)
    have heq : (3/4 : ℝ)/(S+1) = (3/4)*(1/(S+1)) := by ring
    exact h₁'.trans (h₃.trans (h₂.trans (heq.trans_le h₄)))
  unfold criticalValue
  change Real.log (1+1/T)/_ ≤ (3/4 : ℝ)*(Real.log (1+1/S)/_)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hlog (Real.log_pos (by exact_mod_cast hp.one_lt)).le

private theorem firstCritical_nearby {x y : ℝ} (hx : 10 ≤ x) (hlog : 2 ≤ Real.log x)
    (hxy : x ≤ y) (hy : y ≤ (11/10)*x) : (3/4 : ℝ)*firstCritical x < firstCritical y := by
  have hx0 : 0 < x := by linarith
  have hy0 := hx0.trans_le hxy
  have hlx : 0 < Real.log x := by linarith
  have hly := hlx.trans_le (Real.log_le_log hx0 hxy)
  have hY : y+1 ≤ (6/5)*x := by linarith only [hy,hx]
  have hlogY := Real.log_le_log hy0 hy
  rw [Real.log_mul (by norm_num : (11/10 : ℝ) ≠ 0) hx0.ne'] at hlogY
  have he := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 11/10)
  have hlogY' : Real.log y ≤ (21/20)*Real.log x := by linarith only [hlogY,he,hlog]
  have hden : (y+1)*Real.log y ≤ ((6/5)*x)*((21/20)*Real.log x) :=
    mul_le_mul hY hlogY' hly.le (by positivity)
  have hU : firstCritical x ≤ 1/(x*Real.log x) := by
    unfold firstCritical
    rw [← div_div]
    exact div_le_div_of_nonneg_right (by
      linarith only [Real.log_le_sub_one_of_pos (show 0 < 1+1/x by positivity)]) hlx.le
  have hL : 1/((y+1)*Real.log y) ≤ firstCritical y := by
    unfold firstCritical
    rw [← div_div]
    exact div_le_div_of_nonneg_right (inv_add_one_le_log hy0) hly.le
  have hcut : (3/4 : ℝ)/(x*Real.log x) < 1/((y+1)*Real.log y) := by
    apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
    have h := mul_le_mul_of_nonneg_left hden (show (0 : ℝ) ≤ 3/4 by norm_num)
    nlinarith only [h,mul_pos hx0 hlx]
  have hscale : (3/4 : ℝ)*(1/(x*Real.log x)) = (3/4 : ℝ)/(x*Real.log x) := by ring
  exact (mul_le_mul_of_nonneg_left hU (by norm_num)).trans_lt
    (hscale.trans_lt (hcut.trans_le hL))

private theorem squarefree_quotient_of_level_comparison {a : ℕ → ℕ} {z : ℕ → ℝ} {u v : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z) (huv : u < v)
    (hu : ∃ ε, UniqueCAMax ε (a u)) (hv : ∃ ε, UniqueCAMax ε (a v))
    (hsep : (3/4 : ℝ)*firstCritical (z u) < firstCritical (z (v-1))) :
    Squarefree (a v/a u) := by
  have hdiv := unique_ca_divisibility hu hv (ha.strictMono huv).le
  have hq : a v/a u ≠ 0 := (Nat.div_pos (ha.strictMono huv).le hu.choose_spec.1.1).ne'
  apply Nat.squarefree_of_factorization_le_one hq
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_div hdiv,Finsupp.tsub_apply]
    by_contra! h
    have hU := (hz.2.2 u).1
    have hV := (hz.2.2 (v-1)).2
    rw [Nat.sub_add_cancel (by omega : 1 ≤ v)] at hV
    have hU' := (globalCAMax_iff_exponent_boundaries hU.1 hU.2.1).mp hU p hp
    have hV' := (globalCAMax_iff_exponent_boundaries hV.1 hV.2.1).mp hV p hp
    have hle := hV'.2.resolve_left (by omega)
    have hanti := criticalValue_antitone_exponent hp (by omega : 1 ≤ (a u).factorization p+2)
      (show (a u).factorization p+2 ≤ (a v).factorization p by omega)
    have hbound := criticalValue_succ_le_three_quarters hp (by omega : 1 ≤ (a u).factorization p+1)
    exact hsep.not_ge (hle.trans (hanti.trans (hbound.trans
      (mul_le_mul_of_nonneg_left hU'.1 (by norm_num)))))
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact zero_le_one

private theorem quotient_mul {a b c : ℕ} (ha : 0 < a) (hab : a ∣ b) (hbc : b ∣ c) :
    c/a = (b/a)*(c/b) := by
  apply Nat.eq_of_mul_eq_mul_left ha
  rw [Nat.mul_div_cancel' (hab.trans hbc), ← mul_assoc, Nat.mul_div_cancel' hab,Nat.mul_div_cancel' hbc]

private theorem quotient_length_pos {a b : ℕ} (_ha : 0 < a) (hab : a < b) (hd : a ∣ b) :
    0 < (b/a).primeFactorsList.length := by
  have h : 1 < b/a := by
    by_contra! h
    have ht := Nat.mul_le_mul_left a h
    rw [Nat.mul_div_cancel' hd,mul_one] at ht
    exact hab.not_ge ht
  exact List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil _).mpr h)

/-- Counting factors with multiplicity pays for every numerical edge. A
whole two-event level contributes at most three numerical edges. -/
theorem ca_spacing_le_prime_multiplicity {a : ℕ → ℕ} {z : ℕ → ℝ} {u v : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hB : ClassicalCAMaxMultiplicityBound 4) (huv : u < v)
    (hu : ∃ ε, UniqueCAMax ε (a u)) (hv : ∃ ε, UniqueCAMax ε (a v)) :
    2*(v-u) ≤ 3*(a v/a u).primeFactorsList.length := by
  classical
  have ha0 : 0 < a u := hu.choose_spec.1.1
  have hav0 : 0 < a v := hv.choose_spec.1.1
  have hlt := ha.strictMono huv
  have hd := unique_ca_divisibility hu hv hlt.le
  have hu₀ : u ≤ v-1 := by omega
  rcases (hz.1 hu₀).eq_or_lt with he | he
  · let S := (Finset.Icc u v).image a
    have hcard : S.card ≤ 4 := hB _ (hz.2.2 u).1.2.1 S (by
      intro n hn
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hn
      obtain ⟨hi₁,hi₂⟩ := Finset.mem_Icc.mp hi
      by_cases h : i = v
      · subst i
        have hR := (hz.2.2 (v-1)).2
        rw [← he,Nat.sub_add_cancel (by omega : 1 ≤ v)] at hR
        exact hR
      · have hi' : i ≤ v-1 := by omega
        have hzi := ((hz.1 hi₁).antisymm ((hz.1 hi').trans_eq he.symm))
        rw [hzi]
        exact (hz.2.2 i).1)
    have hwidth : v-u ≤ 3 := by
      change ((Finset.Icc u v).image a).card ≤ 4 at hcard
      rw [Finset.card_image_of_injective _ ha.strictMono.injective,Nat.card_Icc] at hcard
      omega
    by_cases h : u+1 = v
    · have hpos := quotient_length_pos ha0 hlt hd
      omega
    · have h₁ : u < u+1 := Nat.lt_succ_self u
      have h₂ : u+1 < v := by omega
      have hd₁ := unique_left_ca_divisibility hu (tail_state_allowed ha (u+1)).1 (ha.strictMono h₁).le
      have hd₂ := unique_right_ca_divisibility (tail_state_allowed ha (u+1)).1 hv (ha.strictMono h₂).le
      have h₀ : 0 < a (u+1) := ha0.trans (ha.strictMono h₁)
      have hq₁ := quotient_length_pos ha0 (ha.strictMono h₁) hd₁
      have hq₂ := quotient_length_pos h₀ (ha.strictMono h₂) hd₂
      rw [quotient_mul ha0 hd₁ hd₂,
        (Nat.perm_primeFactorsList_mul (Nat.div_pos (ha.strictMono h₁).le ha0).ne'
          (Nat.div_pos (ha.strictMono h₂).le h₀).ne').length_eq,List.length_append]
      omega
  · have hex : ∃ j, u ≤ j ∧ j+1 < v ∧ z j < z (j+1) := by
      by_contra! h
      have H (j : ℕ) (hj : u ≤ j) (hj' : j ≤ v-1) : z u = z j := by
        induction j, hj using Nat.le_induction with
        | base => rfl
        | succ j hju ih =>
          exact (ih (by omega)).trans ((hz.1 (Nat.le_succ j)).antisymm
            (h j hju (by omega)))
      exact he.ne (H (v-1) hu₀ le_rfl)
    obtain ⟨j,hju,hjv,hzj⟩ := hex
    have huj : u < j+1 := by omega
    have hu' := unique_at_strict_threshold_increase hz hzj
    have h₁ := ca_spacing_le_prime_multiplicity ha hz hB huj hu hu'
    have h₂ := ca_spacing_le_prime_multiplicity ha hz hB hjv hu' hv
    have ha' : 0 < a (j+1) := ha0.trans (ha.strictMono huj)
    have hd₁ := unique_ca_divisibility hu hu' (ha.strictMono huj).le
    have hd₂ := unique_ca_divisibility hu' hv (ha.strictMono hjv).le
    rw [quotient_mul ha0 hd₁ hd₂,
      (Nat.perm_primeFactorsList_mul (Nat.div_pos (ha.strictMono huj).le ha0).ne'
        (Nat.div_pos (ha.strictMono hjv).le ha').ne').length_eq,List.length_append]
    omega
termination_by v-u
decreasing_by all_goals omega

private theorem mem_primesAtMost {p X : ℕ} : p ∈ primesAtMost X ↔ p.Prime ∧ p ≤ X := by
  simp only [primesAtMost,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff,and_comm]

private theorem primesAtMost_mono : Monotone primesAtMost :=
  fun _ _ h _ hp => mem_primesAtMost.mpr ⟨(mem_primesAtMost.mp hp).1,(mem_primesAtMost.mp hp).2.trans h⟩

private theorem log_div_atTop_zero : Tendsto (fun x : ℝ => Real.log x/x) atTop (𝓝 0) := by
  simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero

private theorem tendsto_div_log_atTop : Tendsto (fun x : ℝ => x/Real.log x) atTop atTop := by
  have H : Tendsto (fun x : ℝ => Real.log x/x) atTop (𝓝[Set.Ioi 0] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨log_div_atTop_zero,(eventually_gt_atTop (1 : ℝ)).mono
      fun _ hx => div_pos (Real.log_pos hx) (zero_lt_one.trans hx)⟩
  refine H.inv_tendsto_nhdsGT_zero.congr (fun _ => ?_)
  exact inv_div _ _

theorem real_prime_counting_asymptotic (hpnt : PrimeCountingAsymptotic) :
    Tendsto (fun x : ℝ => ((primesAtMost ⌊x⌋₊).card : ℝ)/(x/Real.log x)) atTop (𝓝 1) := by
  have hfloor : Tendsto (fun x : ℝ => (⌊x⌋₊ : ℝ)/x) atTop (𝓝 1) := tendsto_nat_floor_div_atTop
  have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hfloor
  rw [Real.log_one] at hlog
  have hlog' : Tendsto (fun x : ℝ => Real.log (⌊x⌋₊ : ℝ)-Real.log x) atTop (𝓝 0) := by
    refine hlog.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
    have hF : 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff' (by decide : (1 : ℕ) ≠ 0)).mpr (by simp; linarith)
    rw [Function.comp_apply,Real.log_div
      (by exact_mod_cast (show ⌊x⌋₊ ≠ 0 by omega)) (by linarith : x ≠ 0)]
  have hratio : Tendsto (fun x : ℝ => Real.log (⌊x⌋₊ : ℝ)/Real.log x) atTop (𝓝 1) := by
    have H := (hlog'.div_atTop Real.tendsto_log_atTop).const_add (1 : ℝ)
    rw [add_zero] at H
    refine H.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    change 1 + (Real.log (⌊x⌋₊ : ℝ)-Real.log x)/Real.log x = _
    field_simp [(Real.log_pos hx).ne']
    ring
  have H := ((hpnt.comp (tendsto_nat_floor_atTop (α := ℝ))).mul hfloor).div hratio one_ne_zero
  simp only [mul_one,div_one] at H
  refine H.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  have hF : 2 ≤ ⌊x⌋₊ := (Nat.le_floor_iff' (by decide : (2 : ℕ) ≠ 0)).mpr (by exact_mod_cast hx)
  have hx0 : 1 < x := by linarith
  have hxF : (1 : ℝ) < ⌊x⌋₊ := by exact_mod_cast (show 1 < ⌊x⌋₊ by omega)
  change (((primesAtMost ⌊x⌋₊).card : ℝ)*Real.log (⌊x⌋₊ : ℝ)/⌊x⌋₊) *
    ((⌊x⌋₊ : ℝ)/x)/(Real.log (⌊x⌋₊ : ℝ)/Real.log x) = _
  field_simp [(Real.log_pos hx0).ne',(Real.log_pos hxF).ne',
    (zero_lt_one.trans hx0).ne',(zero_lt_one.trans hxF).ne']

private theorem eventually_many_primes_between (hpnt : PrimeCountingAsymptotic) (M : ℕ) :
    ∀ᶠ x : ℝ in atTop, M < ((primesAtMost ⌊(11/10 : ℝ)*x⌋₊) \ (primesAtMost ⌊x⌋₊)).card := by
  let C := (11/10 : ℝ)
  have hC : 1 < C := by norm_num [C]
  have hC0 := zero_lt_one.trans hC
  let π (x : ℝ) : ℝ := (primesAtMost ⌊x⌋₊).card
  have hp := real_prime_counting_asymptotic hpnt
  have hpC := hp.comp (tendsto_id.const_mul_atTop hC0)
  have hlog : Tendsto (fun x : ℝ => Real.log x/Real.log (C*x)) atTop (𝓝 1) := by
    have hl := Real.tendsto_log_atTop.comp (tendsto_id.const_mul_atTop hC0)
    have H := (tendsto_const_nhds (x := Real.log C)).div_atTop hl |>.const_sub 1
    rw [sub_zero] at H
    refine H.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with x hx
    have hCx : 1 < C*x := by nlinarith only [hC,hx,mul_pos (sub_pos.mpr hC) (sub_pos.mpr hx)]
    change 1-Real.log C/Real.log (C*x) = _
    apply (eq_div_iff (Real.log_pos hCx).ne').mpr
    rw [sub_mul,one_mul,div_mul_cancel₀ _ (Real.log_pos hCx).ne',
      Real.log_mul hC0.ne' (zero_lt_one.trans hx).ne']
    ring
  have H := ((hpC.mul hlog).const_mul C).sub hp
  simp only [mul_one] at H
  have HT : Tendsto (fun x : ℝ => (π (C*x)-π x)/(x/Real.log x)) atTop (𝓝 (C-1)) := by
    refine H.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with x hx
    have hCx : 1 < C*x := by nlinarith only [hC,hx,mul_pos (sub_pos.mpr hC) (sub_pos.mpr hx)]
    change C*(π (C*x)/(C*x/Real.log (C*x))*(Real.log x/Real.log (C*x))) -
      π x/(x/Real.log x) = _
    field_simp [(zero_lt_one.trans hx).ne',hC0.ne',(Real.log_pos hx).ne',(Real.log_pos hCx).ne']
  have hhalf : 0 < (C-1)/2 := by linarith
  filter_upwards [HT.eventually (Ioi_mem_nhds (show (C-1)/2 < C-1 by linarith)),
    (tendsto_div_log_atTop.const_mul_atTop hhalf).eventually_gt_atTop (M : ℝ),
    eventually_ge_atTop (2 : ℝ)] with x hx hM hx2
  have hx0 : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  have hmono : ⌊x⌋₊ ≤ ⌊C*x⌋₊ := Nat.floor_mono (by nlinarith only [hC,hx0,mul_pos (sub_pos.mpr hC) hx0])
  have hdiff := (lt_div_iff₀ (div_pos hx0 hl)).mp hx
  change M < ((primesAtMost ⌊C*x⌋₊) \ (primesAtMost ⌊x⌋₊)).card
  rw [Finset.card_sdiff_of_subset (primesAtMost_mono hmono)]
  exact_mod_cast (show (M : ℝ) < (((primesAtMost ⌊C*x⌋₊).card - (primesAtMost ⌊x⌋₊).card : ℕ) : ℝ) by
    rw [Nat.cast_sub (Finset.card_le_card (primesAtMost_mono hmono))]
    exact hM.trans hdiff)

/-- For a fixed jump bound, late intervals with unique endpoints have
squarefree quotient and hence satisfy the factor $3/2$ bound of Lemma 3. -/
theorem ca_late_bounded_jump_spacing {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hB : ClassicalCAMaxMultiplicityBound 4)
    (hpnt : PrimeCountingAsymptotic) (M : ℕ) :
    ∀ᶠ u in atTop, ∀ v > u, (∃ ε, UniqueCAMax ε (a u)) →
      (∃ ε, UniqueCAMax ε (a v)) → omega (a v/a u) ≤ M →
        Squarefree (a v/a u) ∧ 2*(v-u) ≤ 3*omega (a v/a u) := by
  have hzTop := tendsto_threshold_atTop hz hsc
  filter_upwards [hzTop.eventually (eventually_many_primes_between hpnt M),
    hzTop.eventually_ge_atTop 10,(tendsto_logThreshold_atTop hsc).eventually_ge_atTop 2] with u hcount hlarge hlog
  intro v huv hu hv hW
  let x := z u
  let y := z (v-1)
  have hxy : x ≤ y := hz.1 (by omega)
  have hdiv := unique_ca_divisibility hu hv (ha.strictMono huv).le
  have hq : a v/a u ≠ 0 := (Nat.div_pos (ha.strictMono huv).le hu.choose_spec.1.1).ne'
  have hy : y ≤ (11/10 : ℝ)*x := by
    by_contra! h
    have hπ : ((primesAtMost ⌊(11/10 : ℝ)*x⌋₊) \ (primesAtMost ⌊x⌋₊)).card ≤ omega (a v/a u) := by
      apply prime_set_card_le_omega hq
      intro p hp
      obtain ⟨hp₁,hp₂⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hp',hpY⟩ := mem_primesAtMost.mp hp₁
      have hxp : x < p := lt_of_not_ge fun h =>
        hp₂ (mem_primesAtMost.mpr ⟨hp',(Nat.le_floor_iff (zero_lt_one.trans (hz.2.1 u)).le).mpr h⟩)
      have hpy : (p : ℝ) < y := ((show (p : ℝ) ≤ (⌊(11/10 : ℝ)*x⌋₊ : ℝ) by exact_mod_cast hpY).trans
        (Nat.floor_le (by positivity [zero_lt_one.trans (hz.2.1 u)]))).trans_lt h
      have hU := (hz.2.2 u).1
      have hV := (hz.2.2 (v-1)).2
      rw [Nat.sub_add_cancel (by omega : 1 ≤ v)] at hV
      have hleft := (globalCAMax_iff_exponent_boundaries hU.1 hU.2.1).mp hU p hp'
      have hright := (globalCAMax_iff_exponent_boundaries hV.1 hV.2.1).mp hV p hp'
      have hn : ¬ p ∣ a u := by
        intro hpd
        have he := hp'.factorization_pos_of_dvd hU.1.ne' hpd
        have ha' := hleft.2.resolve_left he.ne'
        have hb := criticalValue_antitone_exponent hp' (by decide : 1 ≤ 1) he
        have hc := firstCritical_strictAnti (hz.2.1 u) hxp
        rw [firstCritical_nat] at hc
        exact hc.not_ge (ha'.trans hb)
      have hd : p ∣ a v := by
        by_contra! hpd
        have hr := hright.1
        rw [Nat.factorization_eq_zero_of_not_dvd hpd] at hr
        have hc := firstCritical_strictAnti (by exact_mod_cast hp'.one_lt) hpy
        rw [firstCritical_nat] at hc
        exact hc.not_ge hr
      exact ⟨hp',fresh_prime_dvd_exact_quotient hdiv hp' hd hn⟩
    exact hcount.not_ge (hπ.trans hW)
  have hsq := squarefree_quotient_of_level_comparison ha hz huv hu hv (firstCritical_nearby hlarge hlog hxy hy)
  have hlen := ca_spacing_le_prime_multiplicity ha hz hB huv hu hv
  have he : omega (a v/a u) = (a v/a u).primeFactorsList.length := by
    unfold omega Nat.primeFactors
    exact List.toFinset_card_of_nodup hsq.nodup_primeFactorsList
  exact ⟨hsq,he.symm ▸ hlen⟩

theorem ca_unique_endpoints_face_discrepancy {a c : ℕ → ℕ} {z : ℕ → ℝ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hc : StrictMono c) (hu : ∀ j, ∃ ε, UniqueCAMax ε (a (c j))) (j : ℕ) :
    caPrimeJumpSize a c j ≤ caContactSpacing c j ∧
      caContactSpacing c j-caPrimeJumpSize a c j ≤ caFaceExceptionalCount a c j := by
  have hj := hc (Nat.lt_succ_self j)
  have h₁ := ca_omega_quotient_le_spacing ha hz hj (hu j) (hu (j+1))
  have h₂ := ca_spacing_sub_exceptional_le_omega_quotient ha hz hj (hu j) (hu (j+1))
  change caPrimeJumpSize a c j ≤ caContactSpacing c j at h₁
  change caContactSpacing c j-caFaceExceptionalCount a c j ≤ caPrimeJumpSize a c j at h₂
  exact ⟨h₁,by omega⟩

theorem ca_cumulative_exceptional_faces_small {a c : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ} {B : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hB : ClassicalCAMaxMultiplicityBound B) (hsc : CAThresholdScales a z γ) (hc : StrictMono c) :
    Tendsto (fun J : ℕ => (∑ j ∈ Finset.range J, (caFaceExceptionalCount a c j : ℝ))/(c J : ℝ))
      atTop (𝓝 0) := by
  refine (tendsto_const_nhds (x := (0 : ℝ))).squeeze
    ((exceptionalCAEdges_density_zero ha hz hB hsc).comp hc.tendsto_atTop) (fun J => ?_)
    (fun J => div_le_div_of_nonneg_right (ca_cumulative_face_exceptional_count hc J) (Nat.cast_nonneg _))
  positivity

end
end PaperIII
