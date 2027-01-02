module

public import CAFrequency.PrimeWindowAsymptotics

@[expose] public section

open Filter Set
open scoped BigOperators Topology

namespace CAFrequency

noncomputable section

/-- Weighted pair estimate specialized to shifts at most `(log X)^2`.
`S` includes the even-shift factor of two. Uniformity is in the shift up to
this bound, with the cutoff allowed to depend on `ε`. -/
def WeightedPrimePairSieve (B : ℝ) (S : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ h : ℕ, 0 < h → Even h →
    (h : ℝ) ≤ Real.log (X : ℝ) ^ 2 → weightedPrimePairs X h ≤ (B + ε) * S h * (X : ℝ)

def triangularShiftSum (S : ℕ → ℝ) (H : ℕ) : ℝ :=
  ∑ h ∈ Finset.Ico 1 H, ((H - h : ℕ) : ℝ) * S h

private theorem triangularShiftSum_eq_sum_prefixes (S : ℕ → ℝ) (hS0 : S 0 = 0) (H : ℕ) :
    triangularShiftSum S H = ∑ n ∈ Finset.range H, ∑ h ∈ Finset.range (n + 1), S h := by
  have hr : triangularShiftSum S H = ∑ h ∈ Finset.range H, ((H - h : ℕ) : ℝ) * S h := by
    apply Finset.sum_subset ?_ ?_
    · exact fun i hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
    · intro i hi hin
      have he : i = 0 := by have := Finset.mem_range.mp hi; simp only [Finset.mem_Ico] at hin; omega
      simp [he, hS0]
  rw [hr]
  clear hr
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
    have he (h : ℕ) (hh : h ∈ Finset.range H) : ((H + 1 - h : ℕ) : ℝ) = ((H - h : ℕ) : ℝ) + 1 := by
      have hn := Finset.mem_range.mp hh
      rw [show H + 1 - h = H - h + 1 by omega, Nat.cast_add, Nat.cast_one]
    rw [Finset.sum_congr rfl (fun h hh => by rw [he h hh]), Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel_left, Nat.cast_one, one_mul, add_mul, Finset.sum_add_distrib]
    ring

private theorem prefixMean_const_mul_eq (c : ℝ) (f : ℕ → ℝ) (N : ℕ) :
    prefixMean (fun n => c * f n) N = c * prefixMean f N := by
  unfold prefixMean
  rw [← Finset.mul_sum]
  ring

theorem triangularShiftSum_asymptotic (S : ℕ → ℝ) (hS0 : S 0 = 0)
    (hS : Tendsto (prefixMean S) atTop (𝓝 1)) :
    Tendsto (fun H => 2 * triangularShiftSum S H / (H : ℝ) ^ 2) atTop (𝓝 1) := by
  let A (n : ℕ) := ∑ h ∈ Finset.range (n + 1), S h
  let f (n : ℕ) : ℝ := ((n + 1 : ℕ) : ℝ)
  let G (N : ℕ) := 2 * triangularShiftSum S N / (N : ℝ) ^ 2
  let L (N : ℕ) := (2 / (N : ℝ)) * prefixMean f N
  have hL : Tendsto L atTop (𝓝 1) := by
    have h := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_add 1
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    have hsum (Q : ℕ) : (∑ n ∈ Finset.range Q, f n) = (Q : ℝ) * ((Q : ℝ) + 1) / 2 := by
      induction Q with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, ih]; simp only [f, Nat.cast_succ]; ring
    simp only [Function.comp_apply, L, prefixMean, hsum]
    field_simp [hN0]
  have hG (N : ℕ) : G N = (2 / (N : ℝ)) * prefixMean A N := by
    simp only [G, triangularShiftSum_eq_sum_prefixes S hS0, A, prefixMean, div_eq_mul_inv, pow_two, mul_inv]
    ring
  have hshift : Tendsto (fun n : ℕ => n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_right le_rfl) tendsto_id
  have hA (η : ℝ) (hη : 0 < η) : ∀ᶠ n in atTop,
      (1 - η) * f n ≤ A n ∧ A n ≤ (1 + η) * f n := by
    have h := (hS.comp hshift).eventually (Ioo_mem_nhds
      (show 1 - η < 1 by linarith) (show (1 : ℝ) < 1 + η by linarith))
    filter_upwards [h] with n hn
    have hpos : 0 < f n := by dsimp [f]; positivity
    change prefixMean S (n + 1) ∈ Ioo (1 - η) (1 + η) at hn
    rw [show prefixMean S (n + 1) = A n / f n by simp only [prefixMean, A, f, div_eq_mul_inv, mul_comm]] at hn
    exact ⟨(le_div_iff₀ hpos).mp hn.1.le, (div_le_iff₀ hpos).mp hn.2.le⟩
  change Tendsto G atTop (𝓝 1)
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    let η := (1 - b) / 2
    have hη : 0 < η := by dsimp [η]; linarith
    have hcmp := eventually_prefixMean_le_of_eventually_le ((hA η hη).mono fun _ h => h.1) (by norm_num : (0 : ℝ) < 1)
    have htail := ((hL.const_mul (1 - η)).sub ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul 2))
    simp only [mul_one, mul_zero, sub_zero] at htail
    have h' := htail.eventually (Ioi_mem_nhds (show b < 1 - η by dsimp [η]; linarith))
    filter_upwards [hcmp, h'] with N hN hbN
    rw [prefixMean_const_mul_eq] at hN
    have hmul := mul_le_mul_of_nonneg_left hN (show 0 ≤ (2 : ℝ) / N by positivity)
    change b < (1 - η) * L N - 2 * (N : ℝ)⁻¹ at hbN
    rw [hG]
    dsimp [L] at hbN
    nlinarith only [hmul, hbN, show (2 : ℝ) / N = 2 * (N : ℝ)⁻¹ by rw [div_eq_mul_inv]]
  · intro b hb
    let η := (b - 1) / 2
    have hη : 0 < η := by dsimp [η]; linarith
    have hcmp := eventually_prefixMean_le_of_eventually_le ((hA η hη).mono fun _ h => h.2) (by norm_num : (0 : ℝ) < 1)
    have htail := ((hL.const_mul (1 + η)).add ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul 2))
    simp only [mul_one, mul_zero, add_zero] at htail
    have h' := htail.eventually (Iio_mem_nhds (show 1 + η < b by dsimp [η]; linarith))
    filter_upwards [hcmp, h'] with N hN hbN
    rw [prefixMean_const_mul_eq] at hN
    have hmul := mul_le_mul_of_nonneg_left hN (show 0 ≤ (2 : ℝ) / N by positivity)
    change (1 + η) * L N + 2 * (N : ℝ)⁻¹ < b at hbN
    rw [hG]
    dsimp [L] at hbN
    nlinarith only [hmul, hbN, show (2 : ℝ) / N = 2 * (N : ℝ)⁻¹ by rw [div_eq_mul_inv]]

private theorem odd_primePairBases_card_le_one {X h : ℕ} (hh : 0 < h) (ho : ¬ Even h) :
    (primePairBases X h).card ≤ 1 := by
  refine (Finset.card_le_card (t := {2}) ?_).trans_eq (Finset.card_singleton _)
  intro p hp
  obtain ⟨_, hp, hq, _⟩ := Finset.mem_filter.mp hp
  rcases hp.eq_two_or_odd with h | hp'
  · exact Finset.mem_singleton.mpr h
  rcases hq.eq_two_or_odd with h | hq'
  · have := hp.two_le
    omega
  · exact (ho (by rw [Nat.even_iff]; omega)).elim

def smallPrimeCutoff (X : ℕ) : ℕ := ⌊(X : ℝ) / Real.log (X : ℝ) ^ 4⌋₊

private theorem smallPrimeCutoff_asymptotics : Tendsto smallPrimeCutoff atTop atTop ∧
    Tendsto (fun X : ℕ => Real.log (X : ℝ) / Real.log (smallPrimeCutoff X : ℝ)) atTop (𝓝 1) ∧
    Tendsto (fun X => ((smallPrimeCutoff X : ℝ) + 1) * Real.log (X : ℝ) ^ 2 / (X : ℝ))
      atTop (𝓝 0) := by
  let r (X : ℕ) : ℝ := Real.log (X : ℝ) ^ 4 / (X : ℝ)
  let f (X : ℕ) : ℝ := (X : ℝ) / Real.log (X : ℝ) ^ 4
  let M := smallPrimeCutoff
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hX0 : ∀ᶠ X : ℕ in atTop, 1 < (X : ℝ) :=
    (eventually_ge_atTop (2 : ℕ)).mono (fun X hX => by exact_mod_cast (show 1 < X by omega))
  have hr : Tendsto r atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => Real.log x ^ 4 / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 4 one_ne_zero
    exact h.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hrp : ∀ᶠ X : ℕ in atTop, r X ∈ Ioi (0 : ℝ) := hX0.mono (fun X hX =>
    div_pos (pow_pos (Real.log_pos hX) _) (zero_lt_one.trans hX))
  have hf : Tendsto f atTop atTop := by
    have h := (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within r hr hrp).inv_tendsto_nhdsGT_zero
    exact h.congr (fun X => by change (Real.log (X : ℝ) ^ 4 / (X : ℝ))⁻¹ = _; exact inv_div _ _)
  have hM : Tendsto M atTop atTop := by
    refine tendsto_atTop.2 fun U => ?_
    filter_upwards [hf.eventually_ge_atTop (U : ℝ)] with X hX
    by_cases h : U = 0
    · simp [h]
    · exact (Nat.le_floor_iff' h).mpr hX
  have hM1 : ∀ᶠ X in atTop, 1 < (M X : ℝ) :=
    (hM.eventually_ge_atTop 2).mono fun X hX => by exact_mod_cast (show 1 < M X by omega)
  have hratio : Tendsto (fun X => (M X : ℝ) / f X) atTop (𝓝 1) := by
    have hL := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp hf)
    rw [sub_zero] at hL
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL tendsto_const_nhds ?_ ?_
    · filter_upwards [hf.eventually_ge_atTop 1] with X hX
      have hF : 0 < f X := zero_lt_one.trans_le hX
      change 1 - (f X)⁻¹ ≤ (M X : ℝ) / f X
      apply (le_div_iff₀ hF).mpr
      rw [sub_mul, one_mul, inv_mul_cancel₀ hF.ne']
      have h := Nat.lt_floor_add_one (f X)
      change f X < (M X : ℝ) + 1 at h
      linarith only [h]
    · filter_upwards [hf.eventually_ge_atTop 1] with X hX
      exact (div_le_one (zero_lt_one.trans_le hX)).mpr (Nat.floor_le (zero_le_one.trans hX))
  have hdiff : Tendsto (fun X => Real.log (M X : ℝ) - Real.log (f X)) atTop (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
    rw [Real.log_one] at h
    refine h.congr' ?_
    filter_upwards [hM1, hf.eventually_ge_atTop 1] with X hMX hFX
    simp only [Function.comp_apply, Real.log_div (zero_lt_one.trans hMX).ne' (zero_lt_one.trans_le hFX).ne']
  have hloglog : Tendsto (fun X : ℕ => Real.log (Real.log (X : ℝ)) / Real.log (X : ℝ)) atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact h.comp hlog
  have hfn : Tendsto (fun X => Real.log (f X) / Real.log (X : ℝ)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hloglog.const_mul 4)
    simp only [mul_zero, sub_zero] at h
    refine h.congr' ?_
    filter_upwards [hX0] with X hX
    have hlogX := Real.log_pos hX
    change 1 - 4 * (Real.log (Real.log (X : ℝ)) / Real.log (X : ℝ)) = Real.log (f X) / Real.log (X : ℝ)
    dsimp only [f]
    rw [Real.log_div (zero_lt_one.trans hX).ne' (pow_ne_zero _ hlogX.ne'), Real.log_pow]
    field_simp [hlogX.ne']
    ring
  have hMn : Tendsto (fun X => Real.log (M X : ℝ) / Real.log (X : ℝ)) atTop (𝓝 1) := by
    have h := (hdiff.div_atTop hlog).add hfn
    rw [zero_add] at h
    refine h.congr (fun X => ?_)
    change (Real.log (M X : ℝ) - Real.log (f X)) / Real.log (X : ℝ) +
      Real.log (f X) / Real.log (X : ℝ) = _
    rw [← add_div, sub_add_cancel]
  refine ⟨hM, ?_, ?_⟩
  · have h := hMn.inv₀ one_ne_zero
    simpa only [inv_one, inv_div] using h
  · have h₁ := (tendsto_inv_atTop_zero.comp hlog).pow 2
    have h₂ : Tendsto (fun X : ℕ => Real.log (X : ℝ) ^ 2 / (X : ℝ)) atTop (𝓝 0) := by
      have h : Tendsto (fun x : ℝ => Real.log x ^ 2 / x) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
      exact h.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have hupper := h₁.add h₂
    simp only [zero_pow (by decide : 2 ≠ 0), zero_add] at hupper
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun _ => by positivity) ?_
    filter_upwards [hX0] with X hX
    have hlogX := Real.log_pos hX
    have hX' := zero_lt_one.trans hX
    have hfPos : 0 ≤ f X := div_nonneg hX'.le (pow_nonneg hlogX.le _)
    have hm : (M X : ℝ) ≤ f X := Nat.floor_le hfPos
    calc
      _ ≤ (f X + 1) * Real.log (X : ℝ) ^ 2 / (X : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add_left hm _) (sq_nonneg _)) hX'.le
      _ = _ := by
        change (f X + 1) * Real.log (X : ℝ) ^ 2 / (X : ℝ) =
          ((Real.log (X : ℝ))⁻¹) ^ 2 + Real.log (X : ℝ) ^ 2 / (X : ℝ)
        dsimp only [f]
        field_simp [hlogX.ne', hX'.ne']

private theorem logarithmicPrimeWindowLength_tendsto_atTop {t : ℝ} (ht : 0 < t) :
    Tendsto (logarithmicPrimeWindowLength t) atTop atTop := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hL := (logarithmicPrimeWindowLength_asymptotic ht.le).eventually
    (Ioi_mem_nhds (show t / 2 < t by linarith))
  have hgt := Tendsto.const_mul_atTop (show 0 < t / 2 by positivity) hl
  refine tendsto_atTop.2 fun U => ?_
  filter_upwards [hL, hgt.eventually_ge_atTop (U : ℝ), hl.eventually_ge_atTop 1] with X hX hu hx
  change t / 2 < (logarithmicPrimeWindowLength t X : ℝ) / Real.log (X : ℝ) at hX
  exact_mod_cast hu.trans ((lt_div_iff₀ (zero_lt_one.trans_le hx)).mp hX).le

/-- The weighted pair estimate implies the second-moment upper bound with
the same coefficient. The singular-series mean is parity-inclusive. -/
theorem primeWindowSecondMoment_upper_of_weighted {B : ℝ} {S : ℕ → ℝ}
    (hB : 0 ≤ B) (hS0 : S 0 = 0) (hSodd : ∀ h, ¬ Even h → S h = 0)
    (hS : Tendsto (prefixMean S) atTop (𝓝 1)) (hPair : WeightedPrimePairSieve B S)
    (hPNT : PrimeCountingAsymptotic) {t : ℝ} (ht : 0 < t) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ X in atTop, primeWindowSecondMoment t X ≤ t + B * t ^ 2 + ε := by
  intro ε hε
  let e := ε / (2 * (t ^ 2 + 1))
  have he : 0 < e := by dsimp [e]; positivity
  have hb : 0 ≤ B + e := add_nonneg hB he.le
  have he' : e * t ^ 2 < ε := by
    have hpos : 0 < 2 * (t ^ 2 + 1) := by positivity
    dsimp [e]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
    nlinarith only [mul_nonneg hε.le (sq_nonneg t), hε]
  let H := logarithmicPrimeWindowLength t
  let M := smallPrimeCutoff
  let Y (X : ℕ) := X + H X
  have hY : Tendsto Y atTop atTop := tendsto_atTop_mono (fun X => Nat.le_add_right X (H X)) tendsto_id
  have hH := logarithmicPrimeWindowLength_tendsto_atTop ht
  have hXLog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hWidth := logarithmicPrimeWindowLength_asymptotic ht.le
  obtain ⟨hM, hLog, hCut⟩ := smallPrimeCutoff_asymptotics
  let R (X : ℕ) := (2 * triangularShiftSum S (H X) / (H X : ℝ) ^ 2) *
    ((H X : ℝ) / Real.log (X : ℝ)) ^ 2 * (Real.log (X : ℝ) / Real.log (M X : ℝ)) ^ 2 *
      ((Y X : ℝ) / (X : ℝ))
  let U (X : ℕ) := 2 * (((M X : ℝ) + 1) * Real.log (X : ℝ) ^ 2 / (X : ℝ)) *
    ((H X : ℝ) / Real.log (X : ℝ)) ^ 2
  have hR : Tendsto R atTop (𝓝 (t ^ 2)) := by
    have h := ((((triangularShiftSum_asymptotic S hS0 hS).comp hH).mul (hWidth.pow 2)).mul
      (hLog.pow 2)).mul (prime_window_end_ratio ht.le)
    simpa only [R, H, M, Y, Function.comp_apply, one_pow, one_mul, mul_one] using h
  have hU : Tendsto U atTop (𝓝 0) := by
    have h := (hCut.const_mul 2).mul (hWidth.pow 2)
    simpa only [mul_zero, zero_mul] using h
  have htotal := (primeWindowMean_tendsto hPNT ht.le).add (hU.add (hR.const_mul (B + e)))
  rw [zero_add] at htotal
  have hclose := htotal.eventually (Iio_mem_nhds
    (show t + (B + e) * t ^ 2 < t + B * t ^ 2 + ε by nlinarith only [he']))
  filter_upwards [hY.eventually (hPair e he), hM.eventually_ge_atTop 2, hH.eventually_ge_atTop 1,
    hXLog.eventually_ge_atTop (max 1 t), eventually_ge_atTop (2 : ℕ), hclose] with X hp hM2 hH1 hlog hX2 hX
  have hX0 : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlog0 : 0 < Real.log (X : ℝ) := zero_lt_one.trans_le ((le_max_left _ _).trans hlog)
  change 2 ≤ M X at hM2
  change 1 ≤ H X at hH1
  have hM1 : 1 < M X := by omega
  have hMLog := Real.log_pos (show (1 : ℝ) < M X by exact_mod_cast hM1)
  have hH0 : (H X : ℝ) ≠ 0 := by exact_mod_cast (show H X ≠ 0 by omega)
  have hlogY : Real.log (X : ℝ) ≤ Real.log (Y X : ℝ) := Real.log_le_log hX0 (by
    exact_mod_cast Nat.le_add_right X (H X))
  have hW : (H X : ℝ) ≤ Real.log (Y X : ℝ) ^ 2 :=
    (Nat.floor_le (mul_nonneg ht.le hlog0.le)).trans
      (by rw [sq]; exact mul_le_mul ((le_max_right _ _).trans (hlog.trans hlogY)) hlogY hlog0.le (hlog0.le.trans hlogY))
  let C := (B + e) * (Y X : ℝ) / Real.log (M X : ℝ) ^ 2
  have hpoint (j : ℕ) (hj : j ∈ Finset.Ico 1 (H X)) :
      ((primePairBases (Y X) j).card : ℝ) ≤ (M X : ℝ) + 1 + C * S j := by
    obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
    have hgj : (j : ℝ) ≤ (H X : ℝ) := by exact_mod_cast hj2.le
    by_cases hjE : Even j
    · have h₀ := primePairBases_card_le_of_weighted (Y X) j (M X) hM1
      have h₁ := hp j (by omega) hjE (hgj.trans hW)
      have h₂ := div_le_div_of_nonneg_right h₁ (sq_nonneg (Real.log (M X : ℝ)))
      have h₂' : weightedPrimePairs (Y X) j / Real.log (M X : ℝ) ^ 2 ≤ C * S j := by
        convert h₂ using 1
        dsimp only [C]
        ring
      linarith only [h₀, h₂']
    · have h := odd_primePairBases_card_le_one (show 0 < j by omega) hjE (X := Y X)
      rw [hSodd j hjE, mul_zero, add_zero]
      exact (show ((primePairBases (Y X) j).card : ℝ) ≤ 1 by exact_mod_cast h).trans
        (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hsum : (∑ j ∈ Finset.Ico 1 (H X), ((H X - j : ℕ) : ℝ) * ((primePairBases (Y X) j).card : ℝ)) ≤
      ((M X : ℝ) + 1) * (H X : ℝ) ^ 2 + C * triangularShiftSum S (H X) := by
    have hweight : (∑ j ∈ Finset.Ico 1 (H X), ((H X - j : ℕ) : ℝ)) ≤ (H X : ℝ) ^ 2 := by
      have h := Finset.sum_le_sum (s := Finset.Ico 1 (H X)) (g := fun _ => (H X : ℝ))
        (fun j _ => (Nat.cast_le (α := ℝ)).mpr (Nat.sub_le (H X) j))
      simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico] at h
      rw [sq]
      exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le (H X) 1) (Nat.cast_nonneg _))
    calc
      _ ≤ ∑ j ∈ Finset.Ico 1 (H X), ((H X - j : ℕ) : ℝ) * ((M X : ℝ) + 1 + C * S j) :=
        Finset.sum_le_sum (fun j hj => mul_le_mul_of_nonneg_left (hpoint j hj) (Nat.cast_nonneg _))
      _ = ((M X : ℝ) + 1) * ∑ j ∈ Finset.Ico 1 (H X), ((H X - j : ℕ) : ℝ) +
          C * triangularShiftSum S (H X) := by
        unfold triangularShiftSum
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left hweight (by positivity)) _
  have raw := (primeWindowCount_sq_sum_le X (H X)).trans (add_le_add_right
    (mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 2)) _)
  have hNorm : primeWindowSecondMoment t X ≤ primeWindowMean t X + (U X + (B + e) * R X) := by
    have h := div_le_div_of_nonneg_right raw hX0.le
    change (∑ s ∈ Finset.range X, (primeWindowCount s (H X) : ℝ) ^ 2) / (X : ℝ) ≤ _ at h
    rw [add_div] at h
    have heq : 2 * (((M X : ℝ) + 1) * (H X : ℝ) ^ 2 + C * triangularShiftSum S (H X)) / (X : ℝ) =
        U X + (B + e) * R X := by
      dsimp only [C, U, R]
      field_simp [hX0.ne', hlog0.ne', hMLog.ne', hH0]
    rw [heq] at h
    simpa only [primeWindowSecondMoment, primeWindowMean, prefixMean, H, div_eq_mul_inv,
      mul_comm ((X : ℝ)⁻¹)] using h
  exact hNorm.trans hX.le

theorem ca_contact_density_lower_of_weighted_prime_pairs {a c : ℕ → ℕ} {z : ℕ → ℝ}
    {γ α B : ℝ} {k : ℕ} {S : ℕ → ℝ}
    (ha : CATailEnumeration a) (hc : CAContactIndices k α a c)
    (hz : SharedThresholdCoordinates a z) (hsc : CAThresholdScales a z γ)
    (hk : 0 < k) (hα : 0 < α) (hα' : α < 1) (hB : 0 < B)
    (hS0 : S 0 = 0) (hSodd : ∀ h, ¬ Even h → S h = 0)
    (hS : Tendsto (prefixMean S) atTop (𝓝 1)) (hPair : WeightedPrimePairSieve B S)
    (hPNT : PrimeCountingAsymptotic) :
    max (1 - Real.sqrt (B * (1 - α))) 0 ^ 2 ≤
      liminf (prefixMean (indicator (fun i => FixedLevelFaithful.Contact k α (a (i + 1))))) atTop := by
  apply ca_contact_density_lower_of_truncated_gaps ha hc hz hsc hk hα hα' hB
  intro t ht
  apply ca_excess_gap_mean_upper_of_nonempty_windows hz hsc ht.le
  exact primeWindow_nonempty_lower_of_secondMoment ht hB.le (primeWindowMean_tendsto hPNT ht.le)
    (primeWindowSecondMoment_upper_of_weighted hB.le hS0 hSodd hS hPair hPNT ht)

end

end CAFrequency
