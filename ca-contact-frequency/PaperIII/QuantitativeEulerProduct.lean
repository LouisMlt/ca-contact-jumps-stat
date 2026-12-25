import CAEulerBound
import CAFrequency.HullMargins
import PaperIII.ThresholdErrors

/-! The finite Euler-product correction in Lemma 4, valid for every
classical maximizer at the shared threshold. -/
open CAFrequency FixedLevelFaithful Filter Set
open scoped BigOperators Topology
namespace PaperIII
noncomputable section

/-- The logarithm of the Mertens product through the real cutoff. -/
def logMertensProduct (x : ℝ) : ℝ :=
  ∑ p ∈ Nat.primesLE ⌊x⌋₊, -Real.log (1-(p : ℝ)⁻¹)

private theorem primePowerSum_add_one_le {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    primePowerSum p e+1 ≤ 2*(p : ℝ)^e := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  induction e with
  | zero => norm_num [primePowerSum]
  | succ e ih =>
    rw [primePowerSum,Finset.sum_range_succ,← primePowerSum]
    have h := mul_le_mul_of_nonneg_right hp' (pow_nonneg (Nat.cast_nonneg p) e)
    rw [← pow_succ'] at h
    linarith only [ih,h]

private theorem criticalValue_lower {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    1/(2*(p : ℝ)^e*Real.log (p : ℝ)) ≤ criticalValue p e := by
  let S := primePowerSum p e
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hS : 0 < S := (pow_pos (zero_lt_one.trans hp1) _).trans_le (primePowerSum_ge_last he)
  have H := Real.one_sub_inv_le_log_of_pos (show 0 < 1+1/S by positivity)
  have h : 1/(S+1) = 1-(1+1/S)⁻¹ := by field_simp [hS.ne',show S+1 ≠ 0 by positivity]; ring
  have h₁ := one_div_le_one_div_of_le (show 0 < S+1 by positivity) (primePowerSum_add_one_le hp.two_le e)
  rw [h] at h₁
  rw [← one_div_mul_one_div,← div_eq_mul_one_div]
  exact div_le_div_of_nonneg_right (h₁.trans H) (Real.log_pos hp1).le

private theorem next_power_inverse_le {n p : ℕ} {x : ℝ} (hx : 1 < x)
    (hn : GlobalCAMax (firstCritical x) n) (hp : p.Prime) (hpx : (p : ℝ) ≤ x) :
    ((p : ℝ)^(n.factorization p+1))⁻¹ ≤ 2/x := by
  let P := (p : ℝ)^(n.factorization p+1)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hP : 0 < P := pow_pos (zero_lt_one.trans hp1) _
  have hx0 := zero_lt_one.trans hx
  have hl := Real.log_pos hp1
  have hlx := Real.log_pos hx
  have hϕ : firstCritical x ≤ 1/(x*Real.log x) := by
    have H := Real.log_le_sub_one_of_pos (show 0 < 1+1/x by positivity)
    rw [← one_div_mul_one_div,← div_eq_mul_one_div]
    simpa only [firstCritical,one_div] using
      div_le_div_of_nonneg_right (show Real.log (1+1/x) ≤ 1/x by linarith) hlx.le
  have hc := ((globalCAMax_iff_exponent_boundaries hn.1 hn.2.1).mp hn p hp).1
  have h := ((criticalValue_lower hp (by omega : 1 ≤ n.factorization p+1)).trans hc).trans hϕ
  have H : x*Real.log x ≤ 2*P*Real.log (p : ℝ) := by
    have H := (div_le_div_iff₀ (show 0 < 2*P*Real.log (p : ℝ) by positivity) (mul_pos hx0 hlx)).mp h
    simpa only [one_mul] using H
  have H' := H.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (zero_lt_one.trans hp1) hpx)
    (show 0 ≤ 2*P by positivity))
  have H'' : x ≤ 2*P := le_of_mul_le_mul_right H' hlx
  rw [← one_div]
  exact (div_le_div_iff₀ hP hx0).2 (by simpa only [one_mul] using H'')

private theorem neg_log_one_sub_le {t : ℝ} (ht : 0 ≤ t) (h : t ≤ 1/2) :
    0 ≤ -Real.log (1-t) ∧ -Real.log (1-t) ≤ 2*t := by
  have h0 : 0 < 1-t := by linarith
  have h₁ := Real.one_sub_inv_le_log_of_pos h0
  have h₂ : (1-t)⁻¹-1 ≤ 2*t := by
    rw [← one_div,div_sub_one h0.ne']
    apply (div_le_iff₀ h0).2
    nlinarith only [mul_nonneg ht (show 0 ≤ 1-2*t by linarith)]
  exact ⟨neg_nonneg.mpr (Real.log_nonpos h0.le (by linarith)),by linarith only [h₁,h₂]⟩

private theorem rho_prime_power_eq_euler {p e : ℕ} (hp : p.Prime) :
    rho (p^e) = (1-((p : ℝ)^(e+1))⁻¹)/(1-(p : ℝ)⁻¹) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 := zero_lt_one.trans hp1
  have hP := (pow_pos hp0 e).ne'
  have hg := geom_sum_mul (p : ℝ) (e+1)
  have hs : (sigma (p^e) : ℝ) = ∑ j ∈ Finset.range (e+1), (p : ℝ)^j := by
    unfold sigma
    rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
    push_cast
    rfl
  unfold rho
  rw [hs,Nat.cast_pow]
  have hden : 1-(p : ℝ)⁻¹ ≠ 0 := (sub_pos.mpr (inv_lt_one_of_one_lt₀ hp1)).ne'
  apply (div_eq_div_iff hP hden).2
  rw [pow_succ]
  field_simp [hp0.ne',hP]
  nlinarith only [hg,show (p : ℝ)^(e+1) = (p : ℝ)^e*p from pow_succ ..]

private theorem log_rho_prime_power_eq_euler {p e : ℕ} (hp : p.Prime) :
    Real.log (rho (p^e)) =
      -Real.log (1-(p : ℝ)⁻¹)+Real.log (1-((p : ℝ)^(e+1))⁻¹) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hP : 1 < (p : ℝ)^(e+1) := one_lt_pow₀ hp1 (by omega)
  rw [rho_prime_power_eq_euler hp,Real.log_div
    (sub_pos.mpr (inv_lt_one_of_one_lt₀ hP)).ne' (sub_pos.mpr (inv_lt_one_of_one_lt₀ hp1)).ne']
  ring

private theorem prime_power_correction {n p : ℕ} (hp : p ∈ n.primeFactors) :
    0 ≤ -Real.log (1-((p : ℝ)^(n.factorization p+1))⁻¹) ∧
    -Real.log (1-((p : ℝ)^(n.factorization p+1))⁻¹) ≤ 2*((p : ℝ)^(n.factorization p+1))⁻¹ := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  have hP : (p : ℝ) ≤ (p : ℝ)^(n.factorization p+1) := by
    simpa only [pow_one] using
      (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ p)
        (by omega : 1 ≤ n.factorization p+1))
  apply neg_log_one_sub_le (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _))
  exact (inv_anti₀ (by norm_num : (0 : ℝ) < 2) (hp2.trans hP)).trans_eq (by norm_num)

private theorem sqrt_le_cutoff {x : ℝ} (hx : 1 ≤ x) : Real.sqrt x ≤ x :=
  Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hx,by nlinarith only [mul_nonneg (zero_le_one.trans hx) (sub_nonneg.mpr hx)]⟩

private theorem correction_large_primes_le {n : ℕ} {x : ℝ} (hx : 4 ≤ x)
    (hn : GlobalCAMax (firstCritical x) n) :
    (∑ p ∈ n.primeFactors.filter (fun p : ℕ => Real.sqrt x < (p : ℝ)),
      -Real.log (1-((p : ℝ)^(n.factorization p+1))⁻¹)) ≤ 4/Real.sqrt x := by
  let F := n.primeFactors.filter (fun p : ℕ => Real.sqrt x < (p : ℝ))
  let m := ⌊Real.sqrt x⌋₊
  let M := ⌊x⌋₊
  let g (n : ℕ) := (1 : ℝ)/(n-1 : ℝ)
  have hx0 : 0 < x := by linarith
  have hs : 2 ≤ Real.sqrt x := (Real.le_sqrt (by norm_num) hx0.le).mpr (by norm_num; exact hx)
  have hm : 2 ≤ m := (Nat.le_floor_iff (by positivity)).mpr (by exact_mod_cast hs)
  have hmM : m ≤ M := Nat.floor_mono (sqrt_le_cutoff (by linarith))
  have hsub : F ⊆ Finset.Ico (m+1) (M+1) := by
    intro p hp
    obtain ⟨hp',hlarge⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_Ico.mpr
      ⟨(Nat.floor_lt (by positivity)).mpr hlarge,
        Nat.lt_succ_of_le (Nat.mem_primesLE.mp (primeFactors_subset_primesLE (by linarith) hn hp')).1⟩
  have hnonneg (p : ℕ) (hp : p ∈ Finset.Ico (m+1) (M+1)) : 0 ≤ g p-g (p+1) := by
    have H : (2 : ℝ) ≤ p := by exact_mod_cast hm.trans ((Nat.le_succ m).trans (Finset.mem_Ico.mp hp).1)
    have H₀ : 0 < (p : ℝ)-1 := by linarith
    apply sub_nonneg.mpr
    apply one_div_le_one_div_of_le H₀
    rw [Nat.cast_succ]
    linarith
  have hF (p : ℕ) (hp : p ∈ F) : -Real.log (1-((p : ℝ)^(n.factorization p+1))⁻¹) ≤
      2*(g p-g (p+1)) := by
    have hp' := (Finset.mem_filter.mp hp).1
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp').two_le
    have hp0 : 0 < (p : ℝ) := by linarith
    have hp1 : 0 < (p : ℝ)-1 := by linarith
    have hP : (p : ℝ)^2 ≤ (p : ℝ)^(n.factorization p+1) := by
      have h := (Nat.prime_of_mem_primeFactors hp').factorization_pos_of_dvd hn.1.ne'
        (Nat.dvd_of_mem_primeFactors hp')
      exact pow_le_pow_right₀ (by linarith) (by omega)
    have H : ((p : ℝ)^2)⁻¹ ≤ g p-g (p+1) := by
      simp only [g,Nat.cast_succ,add_sub_cancel_right]
      have he : 1/((p : ℝ)-1)-1/p = 1/((p : ℝ)*((p : ℝ)-1)) := by
        field_simp [hp0.ne',hp1.ne']
        ring
      rw [he,← one_div]
      exact one_div_le_one_div_of_le (mul_pos hp0 hp1) (by nlinarith only [hp0])
    exact (prime_power_correction hp').2.trans (mul_le_mul_of_nonneg_left
      ((inv_anti₀ (pow_pos hp0 _) hP).trans H) (by norm_num))
  have hsum : (∑ p ∈ Finset.Ico (m+1) (M+1), (g p-g (p+1))) = g (m+1)-g (M+1) := by
    calc
      _ = ∑ p ∈ Finset.Ico (m+1) (M+1), -(g (p+1)-g p) :=
        Finset.sum_congr rfl fun _ _ => (neg_sub ..).symm
      _ = _ := by
        rw [Finset.sum_neg_distrib,sum_Ico_slope_differences g (Nat.succ_le_succ hmM),neg_sub]
  have hm' : Real.sqrt x/2 ≤ m := by
    have h := Nat.lt_floor_add_one (Real.sqrt x)
    linarith only [h,hs]
  calc
    _ ≤ 2*(∑ p ∈ F, (g p-g (p+1))) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hF
    _ ≤ 2*(∑ p ∈ Finset.Ico (m+1) (M+1), (g p-g (p+1))) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun p hp _ => hnonneg p hp)) (by norm_num)
    _ ≤ 2/m := by
      rw [hsum]
      have h : 0 ≤ g (M+1) := by simp only [g,Nat.cast_succ,add_sub_cancel_right]; positivity
      have h' : g (m+1) = 1/m := by simp only [g,Nat.cast_succ,add_sub_cancel_right]
      rw [h']
      simp only [div_eq_mul_inv,one_mul]
      linarith only [h]
    _ ≤ _ := (div_le_div_iff₀ (Nat.cast_pos.mpr (by omega)) (Real.sqrt_pos.mpr hx0)).mpr (by linarith)

private theorem correction_small_primes_le {n : ℕ} {x : ℝ} (hx : 4 ≤ x)
    (hn : GlobalCAMax (firstCritical x) n) :
    (∑ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Real.sqrt x),
      -Real.log (1-((p : ℝ)^(n.factorization p+1))⁻¹)) ≤ 8/Real.sqrt x := by
  let F := n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Real.sqrt x)
  have hx0 : 0 < x := by linarith
  have hs : 2 ≤ Real.sqrt x := (Real.le_sqrt (by norm_num) hx0.le).mpr (by norm_num; exact hx)
  have hsize : (F.card : ℝ) ≤ 2*Real.sqrt x := by
    have hsub : F ⊆ Finset.range (⌊Real.sqrt x⌋₊+1) :=
      fun p hp => Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_floor_iff (by positivity)).mpr
        (Finset.mem_filter.mp hp).2))
    have h := (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hsub)
    rw [Finset.card_range,Nat.cast_succ] at h
    linarith only [h,Nat.floor_le (Real.sqrt_nonneg x),hs]
  have hF (p : ℕ) (hp : p ∈ F) : -Real.log (1-((p : ℝ)^(n.factorization p+1))⁻¹) ≤ 4/x := by
    have hp' := (Finset.mem_filter.mp hp).1
    have hpx := (Finset.mem_filter.mp hp).2.trans (sqrt_le_cutoff (by linarith : (1 : ℝ) ≤ x))
    have H := next_power_inverse_le (by linarith) hn (Nat.prime_of_mem_primeFactors hp') hpx
    exact ((prime_power_correction hp').2.trans (mul_le_mul_of_nonneg_left H (by norm_num))).trans_eq (by ring)
  calc
    _ ≤ ∑ _p ∈ F, 4/x := Finset.sum_le_sum hF
    _ ≤ (2*Real.sqrt x)*(4/x) := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hsize (by positivity)
    _ = _ := by
      field_simp [hx0.ne',(Real.sqrt_pos.mpr hx0).ne']
      rw [Real.sq_sqrt hx0.le]
      ring

/-- The CA log Euler product differs from the Mertens product by at most
a constant times the inverse square root of the common threshold. -/
theorem ca_log_mertens_correction {n : ℕ} {x : ℝ} (hx : 4 ≤ x)
    (hn : GlobalCAMax (firstCritical x) n) :
    |Real.log (rho n)-logMertensProduct x| ≤ 16/Real.sqrt x := by
  classical
  let F := n.primeFactors
  let G := Nat.primesLE ⌊x⌋₊
  let L (p : ℕ) := -Real.log (1-(p : ℝ)⁻¹)
  let K (p : ℕ) := -Real.log (1-((p : ℝ)^(n.factorization p+1))⁻¹)
  have hx1 : 1 < x := by linarith
  have hx0 := zero_lt_one.trans hx1
  have hsub : F ⊆ G := primeFactors_subset_primesLE hx1 hn
  have hMissing : (G \ F).card ≤ 1 := missing_primes_card_le_one hx1 hn
  have hM (p : ℕ) (hp : p ∈ G \ F) : L p = -Real.log (1-x⁻¹) := by
    have ⟨hpg,hpf⟩ := Finset.mem_sdiff.mp hp
    have ⟨hpx,hprime⟩ := Nat.mem_primesLE.mp hpg
    have hh := coordinate_le_missing_prime hn hprime
      (fun h => hpf (Nat.mem_primeFactors.mpr ⟨hprime,h,hn.1.ne'⟩))
    have H : (p : ℝ) = x := le_antisymm ((by exact_mod_cast hpx : (p : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans
      (Nat.floor_le hx0.le)) hh
    simp only [L,H]
  have hxInv : x⁻¹ ≤ 1/2 :=
    (inv_anti₀ (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ x)).trans_eq (by norm_num)
  have hBx := neg_log_one_sub_le (inv_nonneg.mpr hx0.le) hxInv
  have hM' : (∑ p ∈ G \ F, L p) = ((G \ F).card : ℝ)*(-Real.log (1-x⁻¹)) := by
    rw [← nsmul_eq_mul,← Finset.sum_const]
    exact Finset.sum_congr rfl hM
  have hMiss : (∑ p ∈ G \ F, L p) ≤ 2/x := by
    rw [hM']
    have H := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr hMissing) hBx.1
    rw [Nat.cast_one,one_mul] at H
    exact H.trans (by simpa only [div_eq_mul_inv] using hBx.2)
  have hCorr : (∑ p ∈ F, K p) ≤ 12/Real.sqrt x := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := F) (fun p : ℕ => (p : ℝ) ≤ Real.sqrt x) K]
    have h₁ := correction_small_primes_le hx hn
    have h₂ := correction_large_primes_le hx hn
    simp only [not_le]
    change (∑ p ∈ F.filter (fun p : ℕ => (p : ℝ) ≤ Real.sqrt x), K p) +
      (∑ p ∈ F.filter (fun p : ℕ => Real.sqrt x < (p : ℝ)), K p) ≤ _
    calc
      _ ≤ 8/Real.sqrt x+4/Real.sqrt x := add_le_add h₁ h₂
      _ = _ := by ring
  have hDecomp : Real.log (rho n)-logMertensProduct x = -((∑ p ∈ F, K p)+(∑ p ∈ G \ F, L p)) := by
    rw [log_rho_eq_sum hn.1]
    have H : (∑ p ∈ F, Real.log (rho (p^n.factorization p))) = ∑ p ∈ F, (L p-K p) := by
      exact Finset.sum_congr rfl fun p hp => by
        rw [log_rho_prime_power_eq_euler (Nat.prime_of_mem_primeFactors hp)]
        simp only [L,K,sub_neg_eq_add]
    change (∑ p ∈ F, Real.log (rho (p^n.factorization p)))-(∑ p ∈ G, L p) = _
    rw [H,Finset.sum_sub_distrib,← Finset.sum_sdiff hsub (f := L)]
    ring
  have hnonneg : 0 ≤ (∑ p ∈ F, K p)+(∑ p ∈ G \ F, L p) := by
    rw [hM']
    exact add_nonneg (Finset.sum_nonneg fun p hp => (prime_power_correction hp).1)
      (mul_nonneg (Nat.cast_nonneg _) hBx.1)
  have hMs : 2/x ≤ 2/Real.sqrt x :=
    div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hx0) (sqrt_le_cutoff hx1.le)
  rw [hDecomp,abs_neg,abs_of_nonneg hnonneg]
  simp only [div_eq_mul_inv] at hCorr hMs hMiss ⊢
  linarith only [hCorr,hMiss,hMs,inv_nonneg.mpr (Real.sqrt_nonneg x)]

end
end PaperIII
