module

public import CAFrequency.CAQuantitativeDensity
public import Mathlib.Algebra.Order.Floor.Semifield

@[expose] public section

open Filter FixedLevelFaithful
open scoped BigOperators Topology

namespace CAFrequency

noncomputable section

/-- Primes in the interval `(s, s + H]`, with integer starting point `s`. -/
def integerWindowPrimes (s H : ℕ) : Finset ℕ := (Finset.Ioc s (s + H)).filter Nat.Prime

def nonemptyPrimeStarts (X H : ℕ) : Finset ℕ :=
  (Finset.range X).filter (fun s => (integerWindowPrimes s H).Nonempty)

/-- Consecutive threshold coordinates cannot straddle a first-prime level.
The middle CA state maximizes at both levels, even at tied transitions. -/
theorem no_prime_between_shared_threshold_coordinates {a : ℕ → ℕ} {z : ℕ → ℝ}
    (hz : SharedThresholdCoordinates a z) (i p : ℕ) (hp : Nat.Prime p)
    (hL : z i < (p : ℝ)) (hR : (p : ℝ) < z (i + 1)) : False := by
  let e := (a (i + 1)).factorization p
  obtain ⟨_, hA⟩ := hz.2.2 i
  obtain ⟨hB, _⟩ := hz.2.2 (i + 1)
  have hb₁ := (globalCAMax_iff_exponent_boundaries hA.1 hA.2.1).mp hA p hp
  have hb₂ := (globalCAMax_iff_exponent_boundaries hB.1 hB.2.1).mp hB p hp
  have hlt₁ : criticalValue p 1 < firstCritical (z i) := by
    rw [← firstCritical_nat]
    exact firstCritical_strictAnti (hz.2.1 i) hL
  have hlt₂ : firstCritical (z (i + 1)) < criticalValue p 1 := by
    rw [← firstCritical_nat]
    exact firstCritical_strictAnti (by exact_mod_cast hp.one_lt) hR
  have he : e = 0 := by
    rcases hb₁.2 with he | hle
    · exact he
    · by_contra hn
      exact hlt₁.not_ge (hle.trans (criticalValue_antitone_exponent hp le_rfl (by omega : 1 ≤ e)))
  exact hlt₂.not_ge (by simpa only [e, he, zero_add] using hb₂.1)

private theorem mem_threshold_interval {z : ℕ → ℝ} {s : ℝ} {N : ℕ} (h0 : z 0 ≤ s)
    (hN : s < z N) : ∃ i < N, z i ≤ s ∧ s < z (i + 1) := by
  let hex : ∃ n, s < z n := ⟨N, hN⟩
  let m := Nat.find hex
  have hm := Nat.find_spec hex
  have hmN := Nat.find_min' hex hN
  have hm0 : m ≠ 0 := by
    intro he
    exact h0.not_gt (he ▸ hm)
  refine ⟨m - 1, by dsimp [m] at *; omega, ?_, ?_⟩
  · exact le_of_not_gt (Nat.find_min hex (show m - 1 < m by omega))
  · rwa [Nat.sub_add_cancel (by omega : 1 ≤ m)]

/-- Count all nonempty integer-rooted windows up to the ceiling of a CA
threshold. The error of one per interval accounts for integer endpoints. -/
theorem nonemptyPrimeStarts_card_le_truncated_threshold_widths {a : ℕ → ℕ} {z : ℕ → ℝ}
    (hz : SharedThresholdCoordinates a z) (N H : ℕ) :
    ((nonemptyPrimeStarts ⌈z N⌉₊ H).card : ℝ) ≤
      (⌈z 0⌉₊ : ℕ) + (∑ i ∈ Finset.range N, min (z (i + 1) - z i) (H : ℝ)) + (N : ℝ) := by
  let L (i : ℕ) := max (z i) (z (i + 1) - H)
  let F (i : ℕ) := Finset.Ico ⌈L i⌉₊ ⌈z (i + 1)⌉₊
  let T := Finset.range ⌈z 0⌉₊
  let U := (Finset.range N).biUnion F
  have hsub : nonemptyPrimeStarts ⌈z N⌉₊ H ⊆ T ∪ U := by
    intro s hs
    obtain ⟨hsN, ⟨p, hp⟩⟩ := Finset.mem_filter.mp hs
    have hsZ : (s : ℝ) < z N := Nat.lt_ceil.mp (Finset.mem_range.mp hsN)
    obtain ⟨hpInt, hpPrime⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_Ioc.mp hpInt
    by_cases h : (s : ℝ) < z 0
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr (Nat.lt_ceil.mpr h))
    · obtain ⟨i, hi, hL, hR⟩ := mem_threshold_interval (le_of_not_gt h) hsZ
      have hnext : z (i + 1) ≤ (p : ℝ) := le_of_not_gt fun hlt =>
        no_prime_between_shared_threshold_coordinates hz i p hpPrime
          (hL.trans_lt (by exact_mod_cast hp₁)) hlt
      have hp₃ : (p : ℝ) ≤ (s : ℝ) + H := by exact_mod_cast hp₂
      have hwin : L i ≤ s := max_le hL (by linarith only [hnext, hp₃])
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi,
        Finset.mem_Ico.mpr ⟨Nat.ceil_le.mpr hwin, Nat.lt_ceil.mpr hR⟩⟩)
  have hF (i : ℕ) : ((F i).card : ℝ) ≤ min (z (i + 1) - z i) (H : ℝ) + 1 := by
    have hL : L i ≤ z (i + 1) := max_le (hz.1 (Nat.le_succ i)) (by linarith only [Nat.cast_nonneg (α := ℝ) H])
    have hdiff : z (i + 1) - L i = min (z (i + 1) - z i) (H : ℝ) := by
      dsimp only [L]
      by_cases h : z (i + 1) - z i ≤ (H : ℝ)
      · rw [max_eq_left (by linarith only [h]), min_eq_left h]
      · rw [max_eq_right (by linarith only [lt_of_not_ge h]), min_eq_right (le_of_not_ge h)]
        ring
    dsimp only [F]
    rw [Nat.card_Ico, Nat.cast_sub (Nat.ceil_le_ceil hL), ← hdiff]
    have hUp := Nat.ceil_lt_add_one ((zero_lt_one.trans (hz.2.1 (i + 1))).le)
    exact (sub_le_sub hUp.le (Nat.le_ceil _)).trans_eq (by ring)
  calc
    _ ≤ (T.card : ℝ) + (U.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le T U)
    _ ≤ (T.card : ℝ) + ∑ i ∈ Finset.range N, ((F i).card : ℝ) := by
      exact add_le_add_right (by exact_mod_cast (Finset.card_biUnion_le (s := Finset.range N) (t := F))) _
    _ ≤ (T.card : ℝ) + ∑ i ∈ Finset.range N, (min (z (i + 1) - z i) (H : ℝ) + 1) :=
      add_le_add_right (Finset.sum_le_sum fun i _ => hF i) _
    _ = _ := by simp only [T, Finset.card_range, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]; ring

def logarithmicPrimeWindowLength (t : ℝ) (X : ℕ) : ℕ := ⌊t * Real.log (X : ℝ)⌋₊

theorem nonemptyPrimeStarts_card_le_truncated_threshold_gaps {a : ℕ → ℕ} {z : ℕ → ℝ}
    (hz : SharedThresholdCoordinates a z) (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    let X : ℕ := ⌈z N⌉₊
    ((nonemptyPrimeStarts X (logarithmicPrimeWindowLength t X)).card : ℝ) ≤
      (⌈z 0⌉₊ : ℕ) + Real.log (X : ℝ) * (∑ i ∈ Finset.range N, min (thresholdGaps z i) t) + (N : ℝ) := by
  intro X
  let H := logarithmicPrimeWindowLength t X
  have hX : 1 < (X : ℝ) := (hz.2.1 N).trans_le (Nat.le_ceil _)
  have hlog := Real.log_pos hX
  have hH : (H : ℝ) ≤ t * Real.log (X : ℝ) := Nat.floor_le (mul_nonneg ht hlog.le)
  have h (i : ℕ) (hi : i ∈ Finset.range N) :
      min (z (i + 1) - z i) (H : ℝ) ≤ Real.log (X : ℝ) * min (thresholdGaps z i) t := by
    rw [mul_min_of_nonneg _ _ hlog.le]
    have hiN := (Finset.mem_range.mp hi).le
    have hlogi := Real.log_pos (hz.2.1 i)
    have hzle : z i ≤ (X : ℝ) := (hz.1 hiN).trans (Nat.le_ceil (z N))
    have hdiv := div_le_div_of_nonneg_left (sub_nonneg.mpr (hz.1 (Nat.le_succ i))) hlogi
      (Real.log_le_log (zero_lt_one.trans (hz.2.1 i)) hzle)
    apply min_le_min
    · rw [mul_comm]
      apply (div_le_iff₀ hlog).mp
      exact hdiv
    · simpa only [mul_comm] using hH
  have hsum := Finset.sum_le_sum h
  rw [← Finset.mul_sum] at hsum
  exact (nonemptyPrimeStarts_card_le_truncated_threshold_widths hz N H).trans
    (add_le_add_left (add_le_add_right hsum _) _)

private theorem ca_ceiling_threshold_scale {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ}
    (hz : SharedThresholdCoordinates a z) (hsc : CAThresholdScales a z γ) :
    Tendsto (fun N => (((⌈z N⌉₊ : ℕ) : ℝ) / Real.log ((⌈z N⌉₊ : ℕ) : ℝ)) / (N : ℝ))
      atTop (𝓝 1) := by
  let X (N : ℕ) : ℝ := ((⌈z N⌉₊ : ℕ) : ℝ)
  have hz0 (N : ℕ) : 0 < z N := zero_lt_one.trans (hz.2.1 N)
  have hx0 (N : ℕ) : 0 < X N := (hz0 N).trans_le (Nat.le_ceil _)
  have hzinfty : Tendsto z atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_logThreshold_atTop hsc)).congr (fun i => Real.exp_log (hz0 i))
  have hr : Tendsto (fun N => X N / z N) atTop (𝓝 1) := by
    have h := (tendsto_inv_atTop_zero.comp hzinfty).const_add (1 : ℝ)
    rw [add_zero] at h
    refine tendsto_const_nhds.squeeze h (fun i => (le_div_iff₀ (hz0 i)).mpr ?_) (fun i => ?_)
    · simpa only [one_mul] using Nat.le_ceil (z i)
    · change X i / z i ≤ 1 + (z i)⁻¹
      apply (div_le_iff₀ (hz0 i)).mpr
      rw [add_mul, one_mul, inv_mul_cancel₀ (hz0 i).ne']
      exact (Nat.ceil_lt_add_one (hz0 i).le).le
  have hd : Tendsto (fun N => Real.log (X N) - Real.log (z N)) atTop (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hr
    rw [Real.log_one] at h
    exact h.congr (fun i => by simp only [Function.comp_apply, Real.log_div (hx0 i).ne' (hz0 i).ne'])
  have hlog : Tendsto (fun N => Real.log (X N) / Real.log (z N)) atTop (𝓝 1) := by
    have H := (hd.div_atTop (tendsto_logThreshold_atTop hsc)).const_add (1 : ℝ)
    rw [add_zero] at H
    refine H.congr (fun i => ?_)
    change 1 + (Real.log (X i) - Real.log (z i)) / Real.log (z i) = _
    field_simp [(Real.log_pos (hz.2.1 i)).ne']
    ring
  have H := ((ca_threshold_index_asymptotic_of_threshold_scales hz.2.1 hsc).mul hr).div hlog one_ne_zero
  simp only [mul_one, div_one] at H
  refine H.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with i hi
  have hi0 : (i : ℝ) ≠ 0 := by exact_mod_cast (show i ≠ 0 by omega)
  have hx1 : 1 < X i := (hz.2.1 i).trans_le (Nat.le_ceil _)
  change (z i / Real.log (z i) / (i : ℝ) * (X i / z i)) /
    (Real.log (X i) / Real.log (z i)) = X i / Real.log (X i) / (i : ℝ)
  field_simp [hi0, (hz0 i).ne', (Real.log_pos (hz.2.1 i)).ne', (Real.log_pos hx1).ne']

/-- A lower bound for nonempty integer-rooted windows gives a lower bound
for truncated gaps on the entire CA sequence, with its ties retained. -/
theorem ca_truncated_gap_mean_lower_of_nonempty_windows {a : ℕ → ℕ} {z : ℕ → ℝ} {γ t c : ℝ}
    (hz : SharedThresholdCoordinates a z) (hsc : CAThresholdScales a z γ) (ht : 0 ≤ t)
    (hwin : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
      c - ε ≤ ((nonemptyPrimeStarts X (logarithmicPrimeWindowLength t X)).card : ℝ) / (X : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, c - ε ≤ prefixMean (fun i => min (thresholdGaps z i) t) N := by
  intro ε hε
  let X (N : ℕ) : ℕ := ⌈z N⌉₊
  let C₀ : ℝ := ((⌈z 0⌉₊ : ℕ) : ℝ)
  let E (N : ℕ) : ℝ := (C₀ / (N : ℝ) + 1) / Real.log (X N : ℝ)
  let H (N : ℕ) := logarithmicPrimeWindowLength t (X N)
  have hX1 (N : ℕ) : 1 < (X N : ℝ) := (hz.2.1 N).trans_le (Nat.le_ceil _)
  have hXInf : Tendsto X atTop atTop := by
    have hzinfty : Tendsto z atTop atTop :=
      (Real.tendsto_exp_atTop.comp (tendsto_logThreshold_atTop hsc)).congr
        (fun i => Real.exp_log (zero_lt_one.trans (hz.2.1 i)))
    refine tendsto_atTop.2 fun U => ?_
    filter_upwards [hzinfty.eventually_ge_atTop (U : ℝ)] with N hN
    change U ≤ ⌈z N⌉₊
    exact_mod_cast hN.trans (Nat.le_ceil (z N))
  have hlog := Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hXInf)
  have hE : Tendsto E atTop (𝓝 0) := by
    have hbase := (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)) (a := C₀)).add_const 1
    exact hbase.div_atTop hlog
  have hcoef := ca_ceiling_threshold_scale hz hsc
  have h := ((hcoef.const_mul (c - ε / 2)).sub hE)
  simp only [mul_one, sub_zero] at h
  have hcut := h.eventually (Ioi_mem_nhds (show c - ε < c - ε / 2 by linarith))
  filter_upwards [hcut, eventually_ge_atTop (1 : ℕ), hXInf.eventually (hwin (ε / 2) (by positivity))] with N hN hN1 hX
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog0 := Real.log_pos (hX1 N)
  have hX0 : 0 < (X N : ℝ) := zero_lt_one.trans (hX1 N)
  have hS := nonemptyPrimeStarts_card_le_truncated_threshold_gaps hz N ht
  change ((nonemptyPrimeStarts (X N) (H N)).card : ℝ) ≤ C₀ + Real.log (X N : ℝ) *
    (∑ i ∈ Finset.range N, min (thresholdGaps z i) t) + (N : ℝ) at hS
  change c - ε / 2 ≤ ((nonemptyPrimeStarts (X N) (H N)).card : ℝ) / (X N : ℝ) at hX
  change c - ε < (c - ε / 2) * (((X N : ℝ) / Real.log (X N : ℝ)) / (N : ℝ)) - E N at hN
  refine hN.le.trans ?_
  have hmul := mul_le_mul_of_nonneg_right hX (show
    0 ≤ ((X N : ℝ) / Real.log (X N : ℝ)) / (N : ℝ) by positivity)
  refine (sub_le_sub_right hmul _).trans ?_
  apply (le_of_mul_le_mul_right · (mul_pos hN0 hlog0))
  have hnorm : ((((nonemptyPrimeStarts (X N) (H N)).card : ℝ) / (X N : ℝ) *
      (((X N : ℝ) / Real.log (X N : ℝ)) / (N : ℝ))) - E N) * ((N : ℝ) * Real.log (X N : ℝ)) =
      ((nonemptyPrimeStarts (X N) (H N)).card : ℝ) - C₀ - N := by
    dsimp only [E]
    field_simp [hN0.ne', hlog0.ne', hX0.ne']
    ring
  have hnorm' : prefixMean (fun i => min (thresholdGaps z i) t) N * ((N : ℝ) * Real.log (X N : ℝ)) =
      Real.log (X N : ℝ) * (∑ i ∈ Finset.range N, min (thresholdGaps z i) t) := by
    unfold prefixMean
    field_simp [hN0.ne']
  rw [hnorm, hnorm']
  linarith only [hS]

/-- The unit gap mean converts the lower truncated mean into the upper
excess-gap mean used by margin conservation. -/
theorem ca_excess_gap_mean_upper_of_nonempty_windows {a : ℕ → ℕ} {z : ℕ → ℝ} {γ t c : ℝ}
    (hz : SharedThresholdCoordinates a z) (hsc : CAThresholdScales a z γ) (ht : 0 ≤ t)
    (hwin : ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop,
      c - ε ≤ ((nonemptyPrimeStarts X (logarithmicPrimeWindowLength t X)).card : ℝ) / (X : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
      prefixMean (fun i => max (thresholdGaps z i - t) 0) N ≤ 1 - c + ε := by
  intro ε hε
  have hη : 0 < ε / 2 := by positivity
  have hu := (ca_threshold_gap_empirical_mean_of_threshold_scales hz hsc).eventually
    (Iio_mem_nhds (show (1 : ℝ) < 1 + ε / 2 by linarith))
  filter_upwards [hu, ca_truncated_gap_mean_lower_of_nonempty_windows hz hsc ht hwin (ε / 2) hη] with N hN hl
  have he (i : ℕ) : max (thresholdGaps z i - t) 0 = thresholdGaps z i - min (thresholdGaps z i) t := by
    by_cases h : thresholdGaps z i ≤ t
    · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h), sub_self]
    · rw [min_eq_right (le_of_not_ge h), max_eq_left (sub_nonneg.mpr (le_of_not_ge h))]
  simp_rw [he]
  rw [prefixMean_sub]
  change prefixMean (thresholdGaps z) N < 1 + ε / 2 at hN
  linarith only [hN, hl]

end

end CAFrequency
