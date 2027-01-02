module

public import CAFrequency.CAWindowDomination
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

open Filter FixedLevelFaithful
open scoped BigOperators Topology

namespace CAFrequency

noncomputable section

theorem prefixMean_indicator_nonneg (p : ℕ → Prop) (N : ℕ) : 0 ≤ prefixMean (indicator p) N := by
  unfold prefixMean
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => indicator_nonneg p i)

theorem prefixMean_indicator_le_one (p : ℕ → Prop) (N : ℕ) : prefixMean (indicator p) N ≤ 1 := by
  have h := Finset.sum_le_sum (s := Finset.range N) fun i _ => indicator_le_one p i
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_range] at h
  unfold prefixMean
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (N : ℝ)⁻¹)).trans ?_
  by_cases hn : N = 0
  · simp [hn]
  · simp [show (N : ℝ) ≠ 0 by exact_mod_cast hn]

private theorem eventual_margin_le_contact_gap {a c : ℕ → ℕ} {z : ℕ → ℝ} {γ α ε : ℝ}
    {k : ℕ} (ha : CATailEnumeration a) (hc : CAContactIndices k α a c)
    (hz : SharedThresholdCoordinates a z) (hsc : CAThresholdScales a z γ) (hk : 0 < k)
    (hα : 0 < α) (hα' : α ≤ 1) (hε : 0 < ε) :
    ∀ᶠ i in atTop, supportingMargin (caX α a) (caY k a) (i + 1) ≤
      (1 + ε) * (indicator (fun i => Contact k α (a (i + 1))) i * thresholdGaps z i) := by
  classical
  have hx := caX_strictMono ha hα
  have hy := caY_strictMono ha hk
  filter_upwards [ca_positive_local_margin_eventually_dominated ha hz hsc hk hα hα' hε] with i hi
  have hb := rightSecants_bddAbove_of_contact hx (ca_adjacentContacts ha hc 0).2.1 (i + 1)
  by_cases h : Contact k α (a (i + 1))
  · simpa only [indicator, h, ite_true, one_mul] using (supportingMargin_le_local hx hy 0 i hb).trans (hi 0)
  · have hn := supportingMargin_eq_zero_of_notContact hx hy i hb
      (fun hh => h ((support_contact_equivalence ha (Nat.succ_pos i)).mp hh))
    simp only [hn, indicator, h, ite_false, zero_mul, mul_zero, le_refl]

/-- Use supporting-margin conservation at an arbitrary fixed truncation. -/
theorem ca_contact_density_lower_at_truncation {a c : ℕ → ℕ} {z : ℕ → ℝ} {γ α t A : ℝ}
    {k : ℕ} (ha : CATailEnumeration a) (hc : CAContactIndices k α a c)
    (hz : SharedThresholdCoordinates a z) (hsc : CAThresholdScales a z γ) (hk : 0 < k)
    (hα : 0 < α) (hα' : α ≤ 1) (ht : 0 < t)
    (htrunc : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
      prefixMean (fun i => max (thresholdGaps z i - t) 0) N ≤ A + ε) :
    (α - A) / t ≤ liminf (prefixMean (indicator (fun i => Contact k α (a (i + 1))))) atTop := by
  classical
  let p (i : ℕ) := Contact k α (a (i + 1))
  let D := prefixMean (indicator p)
  let H (i : ℕ) := supportingMargin (caX α a) (caY k a) (i + 1)
  let T (i : ℕ) := max (thresholdGaps z i - t) 0
  change (α - A) / t ≤ liminf D atTop
  apply le_of_forall_lt
  intro v hv
  let b := (v + (α - A) / t) / 2
  have hb : b < (α - A) / t := by dsimp [b]; linarith
  have hvb : v < b := by dsimp [b]; linarith
  let C := t + |A| + 1
  let e := min 1 ((α - A - t * b) / (2 * (C + 3)))
  have hC : 0 < C := by dsimp [C]; linarith [abs_nonneg A]
  have hb' : t * b < α - A := by simpa only [mul_comm] using (lt_div_iff₀ ht).mp hb
  have he : 0 < e := lt_min zero_lt_one (div_pos (by linarith only [hb']) (by positivity))
  have he1 : e ≤ 1 := min_le_left _ _
  have he2 : (C + 3) * e < α - A - t * b := by
    have hh := (le_div_iff₀ (show 0 < 2 * (C + 3) by positivity)).mp
      (show e ≤ (α - A - t * b) / (2 * (C + 3)) from min_le_right _ _)
    nlinarith only [hh, hb']
  have hg (i : ℕ) : indicator p i * thresholdGaps z i ≤ t * indicator p i + T i := by
    by_cases h : p i
    · simp only [indicator, h, ite_true, mul_one, one_mul, T]
      linarith only [le_max_left (thresholdGaps z i - t) 0]
    · simp only [indicator, h, ite_false, mul_zero, zero_mul, zero_add, T, le_max_right]
  have hdom := (eventual_margin_le_contact_gap ha hc hz hsc hk hα hα' he).mono
    (fun i hi => hi.trans (mul_le_mul_of_nonneg_left (hg i) (by linarith only [he])))
  have hmeans := eventually_prefixMean_le_of_eventually_le hdom he
  have hαlim := (ca_supporting_margin_conservation_of_threshold_scales hk hα ha hc hz hsc).eventually
    (Ioi_mem_nhds (show α - e < α by linarith only [he]))
  refine hvb.trans_le (le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le atTop
    (Eventually.of_forall (prefixMean_indicator_le_one p))) ?_)
  filter_upwards [hmeans, hαlim, htrunc e he] with N hN hHN hTN
  have heq : prefixMean (fun i => (1 + e) * (t * indicator p i + T i)) N =
      (1 + e) * (t * D N + prefixMean T N) := by
    have hc (b : ℝ) (f : ℕ → ℝ) :
        prefixMean (fun i => b * f i) N = b * prefixMean f N := by
      unfold prefixMean
      rw [← Finset.mul_sum]
      ring
    rw [hc, prefixMean_add, hc]
  change prefixMean H N ≤ prefixMean (fun i => (1 + e) * (t * indicator p i + T i)) N + e at hN
  rw [heq] at hN
  change α - e < prefixMean H N at hHN
  have hTN' : prefixMean T N ≤ A + e := hTN
  have hD1 : D N ≤ 1 := prefixMean_indicator_le_one p N
  have hCT : t * D N + prefixMean T N ≤ C := by
    dsimp [C]
    linarith only [mul_le_mul_of_nonneg_left hD1 ht.le, hTN', he1, le_abs_self A]
  have herror := mul_le_mul_of_nonneg_left hCT he.le
  by_contra! hbad
  have hbD := mul_le_mul_of_nonneg_left hbad.le ht.le
  nlinarith only [hN, hHN, hTN', herror, he2, hbD, he]

/-- Optimization of the sieve lower bound. The parameter `t` is chosen
after `α` and `B`, before the arithmetic cutoff. -/
theorem ca_contact_density_lower_of_truncated_gaps {a c : ℕ → ℕ} {z : ℕ → ℝ} {γ α B : ℝ}
    {k : ℕ} (ha : CATailEnumeration a) (hc : CAContactIndices k α a c)
    (hz : SharedThresholdCoordinates a z) (hsc : CAThresholdScales a z γ) (hk : 0 < k)
    (hα : 0 < α) (hα' : α < 1) (hB : 0 < B)
    (htrunc : ∀ t : ℝ, 0 < t → ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
      prefixMean (fun i => max (thresholdGaps z i - t) 0) N ≤ 1 - t / (1 + B * t) + ε) :
    max (1 - Real.sqrt (B * (1 - α))) 0 ^ 2 ≤
      liminf (prefixMean (indicator (fun i => Contact k α (a (i + 1))))) atTop := by
  let s := Real.sqrt (B * (1 - α))
  have hs : 0 < s := Real.sqrt_pos.mpr (mul_pos hB (sub_pos.mpr hα'))
  have hs2 : s ^ 2 = B * (1 - α) := Real.sq_sqrt (mul_nonneg hB.le (sub_nonneg.mpr hα'.le))
  change max (1 - s) 0 ^ 2 ≤ _
  by_cases h : s < 1
  · let t := s / (B * (1 - s))
    have ht : 0 < t := div_pos hs (mul_pos hB (sub_pos.mpr h))
    have heq : (α - (1 - t / (1 + B * t))) / t = (1 - s) ^ 2 := by
      have hB1 : B * (1 - s) ≠ 0 := (mul_pos hB (sub_pos.mpr h)).ne'
      have hbt : (1 + B * t) ≠ 0 := by positivity
      have h₁ : 1 + B * t = (1 - s)⁻¹ := by
        dsimp [t]
        field_simp [hB.ne', (sub_pos.mpr h).ne']
        ring
      rw [h₁, div_inv_eq_mul]
      field_simp [ht.ne']
      dsimp [t]
      field_simp [hB1]
      nlinarith only [hs2, congrArg (fun x : ℝ => x * s) hs2]
    rw [max_eq_left (sub_nonneg.mpr h.le), ← heq]
    exact ca_contact_density_lower_at_truncation ha hc hz hsc hk hα hα'.le ht (htrunc t ht)
  · rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt h)), zero_pow (by decide : 2 ≠ 0)]
    exact le_liminf_of_le (isCoboundedUnder_ge_of_eventually_le atTop
      (Eventually.of_forall (prefixMean_indicator_le_one _)))
      (Eventually.of_forall (prefixMean_indicator_nonneg _))

end

end CAFrequency
