module

public import CAFrequency.PrimePairSieve
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Summable

@[expose] public section

open scoped BigOperators Topology
open Filter

namespace CAFrequency

noncomputable section

def pairLocalWeight (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then ((p : ℝ) - 2)⁻¹ else 0

def pairMeanWeight (p : ℕ) : ℝ := pairLocalWeight p / (p : ℝ)

/-- The Euler product over odd primes in the prime-pair singular series. -/
def twinPrimeConstant : ℝ :=
  ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - ((p : ℝ) - 1)⁻¹ ^ 2 else 1

/-- The factor two belongs to even shifts. The values at zero and odd shifts vanish. -/
def primePairSingularSeries (h : ℕ) : ℝ :=
  if 0 < h ∧ Even h then
    2 * twinPrimeConstant * ∏ p ∈ h.primeFactors, (1 + pairLocalWeight p)
  else 0

private theorem pairLocalWeight_nonneg (p : ℕ) : 0 ≤ pairLocalWeight p := by
  unfold pairLocalWeight
  split_ifs with h
  · have hp : (2 : ℝ) < p := by exact_mod_cast h.2
    positivity
  · exact le_rfl

private theorem pairMeanWeight_nonneg (p : ℕ) : 0 ≤ pairMeanWeight p :=
  div_nonneg (pairLocalWeight_nonneg p) (Nat.cast_nonneg p)

private theorem pairMeanWeight_summable : Summable pairMeanWeight := by
  have hs : Summable (fun p : ℕ => 3 * ((p : ℝ) ^ 2)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).mul_left 3
  apply hs.of_nonneg_of_le pairMeanWeight_nonneg
  intro p
  unfold pairMeanWeight pairLocalWeight
  split_ifs with hp
  · have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p from hp.2)
    have hp0 : 0 < (p : ℝ) := by linarith
    have hp2 : 0 < (p : ℝ) - 2 := by linarith
    rw [inv_eq_one_div, div_div, inv_eq_one_div, ← mul_div_assoc, mul_one]
    apply (div_le_div_iff₀ (mul_pos hp2 hp0) (pow_pos hp0 2)).mpr
    nlinarith [mul_nonneg (show 0 ≤ (p : ℝ) - 3 by linarith) hp0.le]
  · rw [zero_div]
    positivity

private theorem pairMeanProd_summable :
    Summable (fun T : Finset ℕ => ∏ p ∈ T, pairMeanWeight p) :=
  summable_finsetProd_of_summable_nonneg pairMeanWeight_nonneg pairMeanWeight_summable

private theorem tsum_pairMeanProd_pos :
    0 < ∑' T : Finset ℕ, ∏ p ∈ T, pairMeanWeight p := by
  have h := pairMeanProd_summable.le_tsum (∅ : Finset ℕ)
    (fun T _ => Finset.prod_nonneg fun p _ => pairMeanWeight_nonneg p)
  simp only [Finset.prod_empty] at h
  exact zero_lt_one.trans_le h

private theorem twinPrimeConstant_eq_inv_sum :
    twinPrimeConstant = (∑' T : Finset ℕ, ∏ p ∈ T, pairMeanWeight p)⁻¹ := by
  have h := (hasProd_one_add_of_hasSum_prod pairMeanProd_summable.hasSum).inv₀
    tsum_pairMeanProd_pos.ne'
  rw [← h.tprod_eq]
  apply tprod_congr
  intro p
  unfold pairMeanWeight pairLocalWeight
  split_ifs with hp
  · have hp2 : (2 : ℝ) < p := by exact_mod_cast hp.2
    have hp0 : (p : ℝ) ≠ 0 := by linarith
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    have hp2' : (p : ℝ) - 2 ≠ 0 := by linarith
    have hpos : 0 < (1 : ℝ) + ((p : ℝ) - 2)⁻¹ / (p : ℝ) := by positivity
    rw [← one_div (1 + ((p : ℝ) - 2)⁻¹ / (p : ℝ))]
    apply (eq_div_iff hpos.ne').mpr
    field_simp [hp0, hp1, hp2']
    ring
  · simp

def pairSubsetWeight (T : Finset ℕ) : ℝ := ∏ p ∈ T, pairLocalWeight p

def pairSubsetModulus (T : Finset ℕ) : ℕ := max 1 (2 * ∏ p ∈ T, p)

private theorem pairSubsetModulus_pos (T : Finset ℕ) : 0 < pairSubsetModulus T :=
  zero_lt_one.trans_le (le_max_left _ _)

private theorem pairSubsetModulus_eq {T : Finset ℕ}
    (hT : ∀ p ∈ T, p.Prime ∧ 2 < p) :
    pairSubsetModulus T = ∏ p ∈ insert 2 T, p := by
  have h2 : (2 : ℕ) ∉ T := fun h => (lt_irrefl _ (hT _ h).2)
  have hpos : 0 < ∏ p ∈ T, p := Finset.prod_pos fun p hp => (hT p hp).1.pos
  rw [pairSubsetModulus, Finset.prod_insert h2, max_eq_right (by omega)]

private theorem pairSubsetWeight_zero {T : Finset ℕ}
    (hT : ¬ ∀ p ∈ T, p.Prime ∧ 2 < p) : pairSubsetWeight T = 0 := by
  obtain ⟨p, hp⟩ := not_forall.mp hT
  obtain ⟨hpT, hn⟩ := not_imp.mp hp
  exact Finset.prod_eq_zero hpT (ite_eq_right hn)

private theorem pairSubsetWeight_div (T : Finset ℕ) :
    pairSubsetWeight T / (pairSubsetModulus T : ℝ) = (1 / 2) * ∏ p ∈ T, pairMeanWeight p := by
  by_cases hT : ∀ p ∈ T, p.Prime ∧ 2 < p
  · have h2 : (2 : ℕ) ∉ T := fun h => (lt_irrefl _ (hT _ h).2)
    rw [pairSubsetModulus_eq hT, Finset.prod_insert h2, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_prod]
    simp only [pairSubsetWeight, pairMeanWeight, Finset.prod_div_distrib]
    ring
  · rw [pairSubsetWeight_zero hT, zero_div]
    obtain ⟨p, hp⟩ := not_forall.mp hT
    obtain ⟨hpT, hn⟩ := not_imp.mp hp
    rw [Finset.prod_eq_zero hpT (show pairMeanWeight p = 0 by rw [pairMeanWeight, pairLocalWeight, ite_eq_right hn, zero_div]),
      mul_zero]

private theorem pairSubsetModulus_dvd_iff {T : Finset ℕ} {h : ℕ} (hh : 0 < h)
    (hT : ∀ p ∈ T, p.Prime ∧ 2 < p) :
    pairSubsetModulus T ∣ h ↔ Even h ∧ T ⊆ h.primeFactors := by
  rw [pairSubsetModulus_eq hT]
  constructor
  · intro hd
    refine ⟨even_iff_two_dvd.mpr ((Finset.dvd_prod_of_mem id (Finset.mem_insert_self 2 T)).trans hd), ?_⟩
    intro p hp
    exact Nat.mem_primeFactors.mpr ⟨(hT p hp).1,
      (Finset.dvd_prod_of_mem id (Finset.mem_insert_of_mem hp)).trans hd, hh.ne'⟩
  · rintro ⟨he, hSub⟩
    have hIns : insert 2 T ⊆ h.primeFactors := Finset.insert_subset_iff.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp he, hh.ne'⟩, hSub⟩
    exact (Finset.prod_dvd_prod_of_subset _ _ id hIns).trans (Nat.prod_primeFactors_dvd h)

def pairSubsetContribution (h : ℕ) (T : Finset ℕ) : ℝ :=
  if 0 < h ∧ pairSubsetModulus T ∣ h then pairSubsetWeight T else 0

private theorem pairSubsetContribution_eq (h : ℕ) (T : Finset ℕ) :
    pairSubsetContribution h T =
      if (0 < h ∧ Even h) ∧ T ∈ h.primeFactors.powerset then pairSubsetWeight T else 0 := by
  by_cases hT : ∀ p ∈ T, p.Prime ∧ 2 < p
  · by_cases hh : 0 < h
    · simp [pairSubsetContribution, pairSubsetModulus_dvd_iff hh hT, hh]
    · simp [pairSubsetContribution, hh]
  · simp [pairSubsetContribution, pairSubsetWeight_zero hT]

private theorem pairSubsetContribution_summable (h : ℕ) : Summable (pairSubsetContribution h) := by
  classical
  apply summable_of_ne_finset_zero (s := h.primeFactors.powerset)
  intro T hT
  simp [pairSubsetContribution_eq, hT]

private theorem primePairSingularSeries_eq_tsum (h : ℕ) :
    primePairSingularSeries h = 2 * twinPrimeConstant * ∑' T, pairSubsetContribution h T := by
  classical
  rw [tsum_eq_sum (s := h.primeFactors.powerset)
    (fun T hT => by simp [pairSubsetContribution_eq, hT])]
  by_cases hh : 0 < h ∧ Even h
  · rw [primePairSingularSeries, ite_eq_left hh, Finset.prod_one_add]
    congr 1
    exact Finset.sum_congr rfl fun T hT => by simp [pairSubsetContribution_eq, hh, hT, pairSubsetWeight]
  · simp [primePairSingularSeries, hh, pairSubsetContribution_eq]

private theorem card_positive_multiples_below {m H : ℕ} (hm : 0 < m) :
    ((Finset.range H).filter fun h => 0 < h ∧ m ∣ h).card = (H - 1) / m := by
  rw [← Finset.card_range ((H - 1) / m)]
  symm
  refine Finset.card_bij (fun k _ => m * (k + 1)) ?_ ?_ ?_
  · intro k hk
    have hk' : k + 1 ≤ (H - 1) / m := by simpa [Nat.succ_le_iff] using hk
    have hle : m * (k + 1) ≤ H - 1 := by
      simpa only [Nat.mul_comm m] using (Nat.le_div_iff_mul_le hm).mp hk'
    have hpos : 0 < m * (k + 1) := by positivity
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpos, dvd_mul_right _ _⟩
  · intro k _ l _ his
    have hl := Nat.mul_left_cancel hm his
    omega
  · intro h hh
    obtain ⟨hlt, hpos, ⟨k, rfl⟩⟩ := Finset.mem_filter.mp hh
    have hle : k ≤ (H - 1) / m := (Nat.le_div_iff_mul_le hm).mpr
      (by have := Finset.mem_range.mp hlt; rw [Nat.mul_comm]; omega)
    have hk : 0 < k := by by_contra hb; simp [show k = 0 by omega] at hpos
    exact ⟨k - 1, Finset.mem_range.mpr (by omega), by rw [show k - 1 + 1 = k by omega]⟩

private theorem multiples_div_le {m H : ℕ} (hm : 0 < m) :
    (((H - 1) / m : ℕ) : ℝ) / (H : ℝ) ≤ 1 / (m : ℝ) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  by_cases h : H = 0
  · simp [h, hm'.le]
  have hH' : (0 : ℝ) < H := by exact_mod_cast (Nat.pos_of_ne_zero h)
  apply (div_le_div_iff₀ hH' hm').mpr
  rw [one_mul]
  exact_mod_cast (Nat.div_mul_le_self (H - 1) m).trans (Nat.sub_le H 1)

private theorem multiples_div_tendsto {m : ℕ} (hm : 0 < m) :
    Tendsto (fun H : ℕ => (((H - 1) / m : ℕ) : ℝ) / (H : ℝ)) atTop (𝓝 (1 / (m : ℝ))) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hinv : Tendsto (fun H : ℕ => (H : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hL := (tendsto_const_nhds (x := 1 / (m : ℝ))).sub (hinv.const_mul (1 / (m : ℝ) + 1))
  simp only [mul_zero, sub_zero] at hL
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hL tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => multiples_div_le hm)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with H hH
  have hH' : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hlo : (H : ℝ) - 1 < (m : ℝ) * ((((H - 1) / m : ℕ) : ℝ) + 1) := by
    have h := Nat.lt_mul_div_succ (H - 1) hm
    exact_mod_cast h
  apply le_of_lt
  apply (lt_div_iff₀ hH').mpr
  field_simp [hm'.ne', hH'.ne'] at *
  nlinarith only [hlo]

private theorem prefixMean_pairSubsetContribution (T : Finset ℕ) (H : ℕ) :
    prefixMean (fun h => pairSubsetContribution h T) H =
      pairSubsetWeight T * ((((H - 1) / pairSubsetModulus T : ℕ) : ℝ) / (H : ℝ)) := by
  rw [prefixMean]
  simp only [pairSubsetContribution, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    card_positive_multiples_below (pairSubsetModulus_pos T)]
  ring

/-- The parity-inclusive singular series averages to one over all shifts. -/
theorem primePairSingularSeries_mean :
    Tendsto (prefixMean primePairSingularSeries) atTop (𝓝 1) := by
  let f := fun H : ℕ => fun T : Finset ℕ => prefixMean (fun h => pairSubsetContribution h T) H
  let b := fun T : Finset ℕ => (1 / 2 : ℝ) * ∏ p ∈ T, pairMeanWeight p
  have hb : Summable b := pairMeanProd_summable.mul_left _
  have hf (T : Finset ℕ) : Tendsto (fun H => f H T) atTop (𝓝 (b T)) := by
    simp_rw [f, prefixMean_pairSubsetContribution]
    rw [show b T = pairSubsetWeight T * (1 / (pairSubsetModulus T : ℝ)) by
      rw [← div_eq_mul_one_div, pairSubsetWeight_div]]
    exact (multiples_div_tendsto (pairSubsetModulus_pos T)).const_mul _
  have hbound : ∀ᶠ H : ℕ in atTop, ∀ T, ‖f H T‖ ≤ b T := by
    filter_upwards with H T
    simp only [f, prefixMean_pairSubsetContribution]
    have hT : 0 ≤ pairSubsetWeight T := Finset.prod_nonneg fun p _ => pairLocalWeight_nonneg p
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hT (by positivity)),
      show b T = pairSubsetWeight T * (1 / (pairSubsetModulus T : ℝ)) by
      rw [← div_eq_mul_one_div, pairSubsetWeight_div]]
    exact mul_le_mul_of_nonneg_left (multiples_div_le (pairSubsetModulus_pos T)) hT
  have h := (tendsto_tsum_of_dominated_convergence hb hf hbound).const_mul (2 * twinPrimeConstant)
  have hlim : 2 * twinPrimeConstant * (∑' T, b T) = 1 := by
    dsimp only [b]
    rw [pairMeanProd_summable.tsum_mul_left, twinPrimeConstant_eq_inv_sum]
    field_simp [tsum_pairMeanProd_pos.ne']
  rw [hlim] at h
  refine h.congr fun H => ?_
  simp only [f, prefixMean, primePairSingularSeries_eq_tsum]
  have hsum : (∑' T, (H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, pairSubsetContribution h T) =
      (H : ℝ)⁻¹ * ∑ h ∈ Finset.range H, ∑' T, pairSubsetContribution h T := by
    simp_rw [Finset.mul_sum]
    rw [Summable.tsum_finsetSum (fun h _ => (pairSubsetContribution_summable h).mul_left _)]
    exact Finset.sum_congr rfl fun h _ => Summable.tsum_mul_left _ (pairSubsetContribution_summable h)
  rw [hsum, ← Finset.mul_sum]
  ring

theorem primePairSingularSeries_zero : primePairSingularSeries 0 = 0 := by
  simp [primePairSingularSeries]

theorem primePairSingularSeries_odd {h : ℕ} (hh : ¬ Even h) : primePairSingularSeries h = 0 := by
  simp [primePairSingularSeries, hh]

/-- The singular series on even shifts in the form used by the weighted sieve. -/
theorem primePairSingularSeries_two_mul {n : ℕ} (hn : 0 < n) :
    primePairSingularSeries (2 * n) =
      2 * twinPrimeConstant *
        ∏ p ∈ n.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
  rw [primePairSingularSeries, ite_eq_left ⟨Nat.mul_pos (by decide) hn, even_two_mul n⟩]
  congr 1
  have hset : (2 * n).primeFactors.filter (fun p => 2 < p) =
      n.primeFactors.filter (fun p => 2 < p) := by
    ext p
    simp only [Finset.mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hp, hd, _⟩, hp2⟩
      rcases hp.dvd_mul.mp hd with h | h
      · exact ((Nat.le_of_dvd (by decide : 0 < 2) h).not_gt hp2).elim
      · exact ⟨⟨hp, h, hn.ne'⟩, hp2⟩
    · rintro ⟨⟨hp, hd, _⟩, hp2⟩
      exact ⟨⟨hp, hd.trans (dvd_mul_left n 2), Nat.mul_ne_zero (by decide) hn.ne'⟩, hp2⟩
  rw [← hset, Finset.prod_filter]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpPrime := (Nat.mem_primeFactors.mp hp).1
  by_cases hp2 : 2 < p
  · have hpr : (2 : ℝ) < p := by exact_mod_cast hp2
    rw [pairLocalWeight, ite_eq_left ⟨hpPrime, hp2⟩, ite_eq_left hp2]
    field_simp [show (p : ℝ) - 2 ≠ 0 by linarith]
    ring
  · simp [pairLocalWeight, hp2]

/-- The weighted sieve input with exponent two and the Fouvry–Grupp constant. -/
def FouvryGruppPrimePairInput : Prop := WeightedPrimePairSieve 3.454 primePairSingularSeries

theorem ca_excess_gap_mean_upper_of_fouvry_grupp {a : ℕ → ℕ} {z : ℕ → ℝ} {γ t : ℝ}
    (hz : SharedThresholdCoordinates a z) (hsc : CAThresholdScales a z γ) (ht : 0 < t)
    (hPair : FouvryGruppPrimePairInput) (hPNT : PrimeCountingAsymptotic) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
      prefixMean (fun i => max (thresholdGaps z i - t) 0) N ≤ 1 - t / (1 + 3.454 * t) + ε := by
  apply ca_excess_gap_mean_upper_of_nonempty_windows hz hsc ht.le
  exact primeWindow_nonempty_lower_of_secondMoment ht (by norm_num)
    (primeWindowMean_tendsto hPNT ht.le)
    (primeWindowSecondMoment_upper_of_weighted (by norm_num) primePairSingularSeries_zero
      (fun _ => primePairSingularSeries_odd) primePairSingularSeries_mean hPair hPNT ht)

theorem ca_contact_density_lower_3454_of_fouvry_grupp {a c : ℕ → ℕ} {z : ℕ → ℝ}
    {γ α : ℝ} {k : ℕ} (ha : CATailEnumeration a) (hc : CAContactIndices k α a c)
    (hz : SharedThresholdCoordinates a z) (hsc : CAThresholdScales a z γ)
    (hk : 0 < k) (hα : 0 < α) (hα' : α < 1)
    (hPair : FouvryGruppPrimePairInput) (hPNT : PrimeCountingAsymptotic) :
    max (1 - Real.sqrt (3.454 * (1 - α))) 0 ^ 2 ≤
      liminf (prefixMean (indicator (fun i => FixedLevelFaithful.Contact k α (a (i + 1))))) atTop :=
  ca_contact_density_lower_of_truncated_gaps ha hc hz hsc hk hα hα' (by norm_num)
    (fun _ ht => ca_excess_gap_mean_upper_of_fouvry_grupp hz hsc ht hPair hPNT)

end

end CAFrequency
