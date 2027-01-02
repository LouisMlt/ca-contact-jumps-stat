module

public import CAFrequency.PrimeWindowMoments
public import CAFrequency.CAThresholdGapLaw

@[expose] public section

open Filter Set
open scoped BigOperators Topology

namespace CAFrequency

noncomputable section

def PrimeCountingAsymptotic : Prop :=
  Tendsto (fun X : ℕ => ((primesAtMost X).card : ℝ) * Real.log (X : ℝ) / X) atTop (𝓝 1)

private theorem tendsto_log_div_self : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
  simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero

theorem primeRankAsymptotic_of_primeCountingAsymptotic (h : PrimeCountingAsymptotic) : PrimeRankAsymptotic := by
  have hp := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hP : Tendsto primeAt atTop atTop := hp.tendsto_atTop
  have hdiff := tendsto_log_div_self.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hP)
  have H := h.comp hP |>.sub hdiff
  rw [sub_zero] at H
  refine H.congr (fun j => ?_)
  have hcount : (primesAtMost (primeAt j)).card = j + 1 := by
    rw [primesAtMost, ← Nat.count_eq_card_filter_range]
    exact Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime j
  have hp' := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j
  have hp1 : 1 < (primeAt j : ℝ) := by exact_mod_cast hp'.one_lt
  simp only [Function.comp_apply, hcount, Nat.cast_succ]
  field_simp [(zero_lt_one.trans hp1).ne', (Real.log_pos hp1).ne']
  ring

theorem logarithmicPrimeWindowLength_asymptotic {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun X => (logarithmicPrimeWindowLength t X : ℝ) / Real.log (X : ℝ)) atTop (𝓝 t) := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlo := (tendsto_const_nhds (x := t)).sub (tendsto_inv_atTop_zero.comp hlog)
  rw [sub_zero] at hlo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with X hX
    have hlog0 := Real.log_pos (show (1 : ℝ) < X by exact_mod_cast (show 1 < X by omega))
    change t - (Real.log (X : ℝ))⁻¹ ≤ (logarithmicPrimeWindowLength t X : ℝ) / Real.log (X : ℝ)
    apply (le_div_iff₀ hlog0).mpr
    have hb := (Nat.lt_floor_add_one (t * Real.log (X : ℝ))).le
    rw [sub_mul, inv_mul_cancel₀ hlog0.ne']
    unfold logarithmicPrimeWindowLength
    linarith only [hb]
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with X hX
    have hlog0 := Real.log_pos (show (1 : ℝ) < X by exact_mod_cast (show 1 < X by omega))
    exact (div_le_iff₀ hlog0).mpr (Nat.floor_le (mul_nonneg ht hlog0.le))

private theorem prime_window_length_over_cutoff {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun X => (logarithmicPrimeWindowLength t X : ℝ) / (X : ℝ)) atTop (𝓝 0) := by
  have h := (logarithmicPrimeWindowLength_asymptotic ht).mul
    (tendsto_log_div_self.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with X hX
  have hlog0 := Real.log_pos (show (1 : ℝ) < X by exact_mod_cast (show 1 < X by omega))
  change ((logarithmicPrimeWindowLength t X : ℝ) / Real.log (X : ℝ)) * (Real.log (X : ℝ) / X) = _
  rw [← mul_div_assoc, div_mul_cancel₀ _ hlog0.ne']

theorem prime_window_end_ratio {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun X => ((X + logarithmicPrimeWindowLength t X : ℕ) : ℝ) / (X : ℝ)) atTop (𝓝 1) := by
  have h := (prime_window_length_over_cutoff ht).const_add (1 : ℝ)
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with X hX
  have hX0 : (X : ℝ) ≠ 0 := by exact_mod_cast (show X ≠ 0 by omega)
  rw [Nat.cast_add, add_div, div_self hX0]

private theorem prime_window_end_log_ratio {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun X => Real.log ((X + logarithmicPrimeWindowLength t X : ℕ) : ℝ) / Real.log (X : ℝ))
      atTop (𝓝 1) := by
  have h := (Real.continuousAt_log one_ne_zero).tendsto.comp (prime_window_end_ratio ht)
  rw [Real.log_one] at h
  have hd : Tendsto (fun X => Real.log ((X + logarithmicPrimeWindowLength t X : ℕ) : ℝ) - Real.log (X : ℝ))
      atTop (𝓝 0) := by
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with X hX
    have hX0 : (X : ℝ) ≠ 0 := by exact_mod_cast (show X ≠ 0 by omega)
    have hY0 : ((X + logarithmicPrimeWindowLength t X : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (show X + logarithmicPrimeWindowLength t X ≠ 0 by omega)
    simp only [Function.comp_apply, Real.log_div hY0 hX0]
  have B := (hd.div_atTop (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))).const_add 1
  rw [add_zero] at B
  refine B.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with X hX
  have hlog0 := Real.log_pos (show (1 : ℝ) < X by exact_mod_cast (show 1 < X by omega))
  dsimp
  field_simp [hlog0.ne']
  ring

def primeWindowMean (t : ℝ) (X : ℕ) : ℝ :=
  prefixMean (fun s => (primeWindowCount s (logarithmicPrimeWindowLength t X) : ℝ)) X

def primeWindowSecondMoment (t : ℝ) (X : ℕ) : ℝ :=
  prefixMean (fun s => (primeWindowCount s (logarithmicPrimeWindowLength t X) : ℝ) ^ 2) X

theorem primeWindowMean_tendsto (hPNT : PrimeCountingAsymptotic) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (primeWindowMean t) atTop (𝓝 t) := by
  let H := logarithmicPrimeWindowLength t
  let Y (X : ℕ) := X + H X
  let π (X : ℕ) : ℝ := (primesAtMost X).card
  have hYInf : Tendsto Y atTop atTop :=
    tendsto_atTop_mono (fun X => Nat.le_add_right X (H X)) tendsto_id
  have hUpper : Tendsto (fun X => (H X : ℝ) * π (Y X) / (X : ℝ)) atTop (𝓝 t) := by
    have C := (((logarithmicPrimeWindowLength_asymptotic ht).mul (hPNT.comp hYInf)).mul
      (prime_window_end_ratio ht)).div (prime_window_end_log_ratio ht) one_ne_zero
    simp only [mul_one, div_one] at C
    refine C.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with X hX
    have hX0 : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
    have hY : X ≤ Y X := Nat.le_add_right X _
    have hY0 : 0 < (Y X : ℝ) := hX0.trans_le (by exact_mod_cast hY)
    have hl := Real.log_pos (show (1 : ℝ) < X by exact_mod_cast (show 1 < X by omega))
    have hl' := Real.log_pos (show (1 : ℝ) < Y X by exact_mod_cast (show 1 < Y X by omega))
    change (↑(H X) / Real.log (X : ℝ) * (π (Y X) * Real.log (Y X : ℝ) / ↑(Y X)) *
      ((Y X : ℝ) / (X : ℝ))) / (Real.log (Y X : ℝ) / Real.log (X : ℝ)) = _
    field_simp [hX0.ne', hY0.ne', hl.ne', hl'.ne']
  have hcentral : Tendsto (fun X => (H X : ℝ) * π X / (X : ℝ)) atTop (𝓝 t) := by
    have h := (logarithmicPrimeWindowLength_asymptotic ht).mul hPNT
    rw [mul_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with X hX
    have hl := Real.log_pos (show (1 : ℝ) < X by exact_mod_cast (show 1 < X by omega))
    change ↑(H X) / Real.log (X : ℝ) * (π X * Real.log (X : ℝ) / (X : ℝ)) = _
    field_simp [hl.ne']
  have hSmall : Tendsto (fun X => (H X : ℝ) ^ 2 / (X : ℝ)) atTop (𝓝 0) := by
    have hl : Tendsto (fun x : ℝ => (Real.log x) ^ 2 / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    have Hlim := ((logarithmicPrimeWindowLength_asymptotic ht).pow 2).mul
      (hl.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    rw [mul_zero] at Hlim
    refine Hlim.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with X hX
    have hl := Real.log_pos (show (1 : ℝ) < X by exact_mod_cast (show 1 < X by omega))
    change (↑(H X) / Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ) ^ 2 / (X : ℝ)) = _
    rw [div_pow, ← mul_div_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hl.ne')]
  have hLower := hcentral.sub hSmall
  rw [sub_zero] at hLower
  have Hlb : Tendsto (fun X => (H X : ℝ) * (π X - (H X : ℝ)) / (X : ℝ)) atTop (𝓝 t) := by
    simpa only [mul_sub, sub_div, sq] using hLower
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' Hlb hUpper ?_ ?_
  · exact Eventually.of_forall fun X => by
      have h := div_le_div_of_nonneg_right (primeWindowCount_first_moment_bounds X (H X)).1 (Nat.cast_nonneg X)
      simpa only [primeWindowMean, prefixMean, div_eq_mul_inv, mul_comm ((X : ℝ)⁻¹)] using h
  · exact Eventually.of_forall fun X => by
      have h := div_le_div_of_nonneg_right (primeWindowCount_first_moment_bounds X (H X)).2 (Nat.cast_nonneg X)
      simpa only [primeWindowMean, prefixMean, div_eq_mul_inv, mul_comm ((X : ℝ)⁻¹)] using h

/-- Convert a second-moment upper bound to the nonempty-window lower bound
at the same fixed width. -/
theorem primeWindow_nonempty_lower_of_secondMoment {t B : ℝ} (ht : 0 < t) (hB : 0 ≤ B)
    (hmean : Tendsto (primeWindowMean t) atTop (𝓝 t))
    (hsecond : ∀ ε : ℝ, 0 < ε → ∀ᶠ X in atTop, primeWindowSecondMoment t X ≤ t + B * t ^ 2 + ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, t / (1 + B * t) - ε ≤
      ((nonemptyPrimeStarts X (logarithmicPrimeWindowLength t X)).card : ℝ) / (X : ℝ) := by
  intro ε hε
  let L := t + B * t ^ 2
  have hL : 0 < L := add_pos_of_pos_of_nonneg ht (mul_nonneg hB (sq_nonneg _))
  have heq : t ^ 2 / L = t / (1 + B * t) := by
    have hd : 0 < 1 + B * t := by positivity
    dsimp [L]
    field_simp [hL.ne', hd.ne', ht.ne']
  have hα : Tendsto (fun e : ℝ => t ^ 2 / (L + e)) (𝓝 0) (𝓝 (t / (1 + B * t))) := by
    have h := (tendsto_const_nhds (x := t ^ 2)).div
      ((tendsto_id (x := (𝓝 (0 : ℝ)))).const_add L) (by simpa using hL.ne')
    change Tendsto (fun e : ℝ => t ^ 2 / (L + e)) (𝓝 0) (𝓝 (t ^ 2 / (L + 0))) at h
    simpa only [add_zero, heq] using h
  have hnear := (hα.mono_left (show 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ) from nhdsWithin_le_nhds)).eventually
    (Ioi_mem_nhds (show t / (1 + B * t) - ε / 2 < t / (1 + B * t) by linarith))
  have hpos : ∀ᶠ e : ℝ in 𝓝[>] (0 : ℝ), 0 < e := self_mem_nhdsWithin
  obtain ⟨e, he, he'⟩ := (hpos.and hnear).exists
  have hE : 0 < e := he
  have hLe : 0 < L + e := add_pos hL hE
  have hlim := ((hmean.pow 2).div_const (L + e)).eventually
    (Ioi_mem_nhds (show t / (1 + B * t) - ε < t ^ 2 / (L + e) by linarith only [he', hε]))
  filter_upwards [hlim, hsecond e hE, eventually_ge_atTop (1 : ℕ)] with X hX hS hX1
  let H := logarithmicPrimeWindowLength t X
  let P := ((nonemptyPrimeStarts X H).card : ℝ) / (X : ℝ)
  have hX0 : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hp0 : 0 ≤ P := by dsimp [P]; positivity
  have hh : primeWindowMean t X ^ 2 ≤ P * primeWindowSecondMoment t X := by
    have h := div_le_div_of_nonneg_right (primeWindowCount_sum_sq_le_nonempty_mul_second X H)
      (show 0 ≤ (X : ℝ) ^ 2 by positivity)
    convert h using 1 <;> dsimp only [primeWindowMean, primeWindowSecondMoment, P, H, prefixMean] <;>
      field_simp [hX0.ne']
  change t / (1 + B * t) - ε < primeWindowMean t X ^ 2 / (L + e) at hX
  exact hX.le.trans ((div_le_iff₀ hLe).mpr (hh.trans (mul_le_mul_of_nonneg_left hS hp0)))

end

end CAFrequency
