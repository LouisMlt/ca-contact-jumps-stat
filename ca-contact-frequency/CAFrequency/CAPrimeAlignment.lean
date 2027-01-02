module

public import CAFrequency.ThresholdGapMean
public import CAFrequency.PrimeGapProduct
public import CASimpleTransitions
public import CACleanWindows

@[expose] public section

open Set FixedLevelFaithful
open Filter
open scoped BigOperators Topology

namespace CAFrequency

/-- A numerical edge on which a prime enters the factorization for the
first time. Edges retain their indices in the complete CA enumeration. -/
def FreshPrimeEdge (a : ℕ → ℕ) (i p : ℕ) : Prop :=
  Nat.Prime p ∧ ¬ p ∣ a i ∧ a (i + 1) = a i * p

/-- A clean edge is a first-prime transition at a simple critical level.
Freshness alone can hold on two different edges of a tied level. -/
def SimpleFreshPrimeEdge (a : ℕ → ℕ) (i p : ℕ) : Prop :=
  FreshPrimeEdge a i p ∧ ∀ q b : ℕ, Nat.Prime q → 1 ≤ b →
    criticalValue q b = criticalValue p 1 → q = p ∧ b = 1

theorem threshold_eq_prime_of_freshPrimeEdge {a : ℕ → ℕ} {z : ℕ → ℝ} {i p : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (he : FreshPrimeEdge a i p) : z i = p := by
  obtain ⟨hp, hpn, hstep⟩ := he
  have ha0 : 0 < a i := by have := (tail_state_allowed ha i).2; omega
  have hcrit := ca_threshold_log_increment hz i
  rw [hstep, rho_mul_fresh_prime hp hpn, Real.log_mul (rho_pos ha0).ne' (by positivity),
    Nat.cast_mul, Real.log_mul (by exact_mod_cast ha0.ne') (by exact_mod_cast hp.ne_zero),
    add_sub_cancel_left, add_sub_cancel_left] at hcrit
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have heq : firstCritical (p : ℝ) = firstCritical (z i) :=
    (div_eq_iff (Real.log_pos hp1).ne').mpr hcrit
  rcases lt_trichotomy (z i) (p : ℝ) with h | h | h
  · exact ((firstCritical_strictAnti (hz.2.1 i) h).ne heq).elim
  · exact h
  · exact ((firstCritical_strictAnti hp1 h).ne heq.symm).elim

theorem no_prime_between_adjacent_freshPrimeEdges {a : ℕ → ℕ} {z : ℕ → ℝ} {i p q : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (he : FreshPrimeEdge a i p) (hf : FreshPrimeEdge a (i + 1) q) :
    p < q ∧ ∀ r : ℕ, Nat.Prime r → p < r → r < q → False := by
  have hzi := threshold_eq_prime_of_freshPrimeEdge ha hz he
  have hzj := threshold_eq_prime_of_freshPrimeEdge ha hz hf
  have hle := hz.1 (Nat.le_succ i)
  rw [hzi, hzj] at hle
  have hlt : p < q := by
    refine lt_of_le_of_ne (by exact_mod_cast hle) ?_
    rintro rfl
    exact hf.2.1 (he.2.2.symm ▸ dvd_mul_left p (a i))
  refine ⟨hlt, ?_⟩
  intro r hr hpr hrq
  let e := (a (i + 1)).factorization r
  have hA := (hz.2.2 i).2
  have hB := (hz.2.2 (i + 1)).1
  rw [hzi, firstCritical_nat] at hA
  rw [hzj, firstCritical_nat] at hB
  have hpc := criticalValue_pos he.1 (by omega : 1 ≤ 1)
  have hqc := criticalValue_pos hf.1 (by omega : 1 ≤ 1)
  have hb₁ := (globalCAMax_iff_exponent_boundaries hA.1 hpc).mp hA r hr
  have hb₂ := (globalCAMax_iff_exponent_boundaries hB.1 hqc).mp hB r hr
  have hlt₁ : criticalValue r 1 < criticalValue p 1 := by
    rw [← firstCritical_nat, ← firstCritical_nat]
    exact firstCritical_strictAnti (by exact_mod_cast he.1.one_lt) (by exact_mod_cast hpr)
  have hlt₂ : criticalValue q 1 < criticalValue r 1 := by
    rw [← firstCritical_nat, ← firstCritical_nat]
    exact firstCritical_strictAnti (by exact_mod_cast hr.one_lt) (by exact_mod_cast hrq)
  have he0 : e = 0 := by
    rcases hb₁.2 with he0 | hle
    · exact he0
    · by_contra hn
      exact (hlt₁.not_ge (hle.trans (criticalValue_antitone_exponent hr le_rfl (by omega : 1 ≤ e))))
  exact hlt₂.not_ge (by simpa only [e, he0, zero_add] using hb₂.1)

theorem freshPrimeRun_consecutive_primeAt {a : ℕ → ℕ} {z : ℕ → ℝ} {i m : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z) (hm : 0 < m)
    {p : ℕ → ℕ} (h : ∀ j < m, FreshPrimeEdge a (i + j) (p j)) :
    ∃ b, ∀ j < m, primeAt (b + j) = p j := by
  have hInf : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  obtain ⟨b, _, hb⟩ := Nat.exists_lt_card_nth_eq (h 0 hm).1
  refine ⟨b, ?_⟩
  intro j
  induction j with
  | zero => intro _; exact hb
  | succ j ih =>
    intro hj
    have hp := ih (by omega)
    obtain ⟨q, _, hq⟩ := Nat.exists_lt_card_nth_eq (h (j + 1) hj).1
    change primeAt q = p (j + 1) at hq
    have hnext := no_prime_between_adjacent_freshPrimeEdges ha hz (h j (by omega))
      (by simpa only [Nat.add_assoc] using h (j + 1) hj)
    have hlt : b + j < q := (Nat.nth_lt_nth hInf).mp (by
      change primeAt (b + j) < primeAt q
      rw [hp, hq]
      exact hnext.1)
    have heq : q = b + j + 1 := by
      by_contra hn
      have hmiddle := Nat.nth_mem_of_infinite hInf (b + j + 1)
      have hL : p j < primeAt (b + j + 1) := by
        rw [← hp]
        exact (Nat.nth_lt_nth hInf).mpr (Nat.lt_succ_self _)
      have hR : primeAt (b + j + 1) < p (j + 1) := by
        rw [← hq]
        exact (Nat.nth_lt_nth hInf).mpr (by omega)
      exact hnext.2 _ hmiddle hL hR
    simpa only [heq, Nat.add_assoc] using hq

theorem thresholdGaps_eq_normalizedPrimeGap_of_freshPrimeRun {a : ℕ → ℕ} {z : ℕ → ℝ}
    {i m : ℕ} (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z) (hm : 0 < m)
    {p : ℕ → ℕ} (h : ∀ j < m, FreshPrimeEdge a (i + j) (p j)) :
    ∃ b, (∀ j < m, z (i + j) = primeAt (b + j)) ∧
      ∀ j, j + 1 < m → thresholdGaps z (i + j) = normalizedPrimeGap (b + j) := by
  obtain ⟨b, hb⟩ := freshPrimeRun_consecutive_primeAt ha hz hm h
  have hcoord (j : ℕ) (hj : j < m) : z (i + j) = primeAt (b + j) := by
    rw [hb j hj, threshold_eq_prime_of_freshPrimeEdge ha hz (h j hj)]
  refine ⟨b, hcoord, fun j hj => ?_⟩
  simp only [thresholdGaps, normalizedPrimeGap, Nat.add_assoc, hcoord j (by omega), hcoord (j + 1) hj]

theorem higher_event_of_not_simpleFreshPrimeEdge {a : ℕ → ℕ} {z : ℕ → ℝ} {i : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hbad : ¬ ∃ p, SimpleFreshPrimeEdge a i p) :
    ∃ p b, Nat.Prime p ∧ 2 ≤ b ∧ criticalValue p b = firstCritical (z i) := by
  classical
  let ε := firstCritical (z i)
  have hε := firstCritical_pos (hz.2.1 i)
  obtain ⟨hleft, hright⟩ := hz.2.2 i
  have hlt := ha.strictMono (Nat.lt_succ_self i)
  change a i < a (i + 1) at hlt
  by_contra hn
  have hone (p b : ℕ) (hp : Nat.Prime p) (hb : 1 ≤ b) (he : criticalValue p b = ε) : b = 1 := by
    by_contra hne
    exact hn ⟨p, b, hp, by omega, he⟩
  have hsome : ∃ p, Nat.Prime p ∧ criticalValue p 1 = ε := by
    by_contra hc
    have hno (p b : ℕ) (hp : Nat.Prime p) (hb : 1 ≤ b) : criticalValue p b ≠ ε :=
      fun he => hc ⟨p, hp, (hone p b hp hb he) ▸ he⟩
    have heq : (a i).factorization = (a (i + 1)).factorization := by
      ext p
      by_cases hp : Nat.Prime p
      · exact exponent_boundary_eq_of_noncritical hp
          ((globalCAMax_iff_exponent_boundaries hleft.1 hε).mp hleft p hp)
          ((globalCAMax_iff_exponent_boundaries hright.1 hε).mp hright p hp)
          (fun b hb => hno p b hp hb)
      · simp only [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact hlt.ne (Nat.factorization_inj hleft.1.ne' hright.1.ne' heq)
  obtain ⟨p, hp, he⟩ := hsome
  have hs : ∀ q b : ℕ, Nat.Prime q → 1 ≤ b →
      criticalValue q b = criticalValue p 1 → q = p ∧ b = 1 := by
    intro q b hq hb hb'
    have hb1 := hone q b hq hb (hb'.trans he)
    subst b
    rw [← firstCritical_nat, ← firstCritical_nat] at hb'
    have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hq1 : 1 < (q : ℝ) := by exact_mod_cast hq.one_lt
    rcases lt_trichotomy q p with h | h | h
    · exact ((firstCritical_strictAnti hq1 (by exact_mod_cast h)).ne hb'.symm).elim
    · exact ⟨h, rfl⟩
    · exact ((firstCritical_strictAnti hp1 (by exact_mod_cast h)).ne hb').elim
  obtain ⟨L, hL, hLn, hLa, hRa, H⟩ := exactly_two_at_simple_first_event hp hs
  have hLlt : L < L * p := lt_mul_of_one_lt_right hL hp.one_lt
  have hA := H (a i) |>.mp (he ▸ hleft)
  have hB := H (a (i + 1)) |>.mp (he ▸ hright)
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · omega
  · exact hbad ⟨p, ⟨hp, hA.symm ▸ hLn, by rw [hA, hB]⟩, hs⟩
  · omega
  · omega

theorem simpleFreshPrimeEdge_unique_index {a : ℕ → ℕ} {z : ℕ → ℝ} {i j p : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hi : SimpleFreshPrimeEdge a i p) (hj : SimpleFreshPrimeEdge a j p) : i = j := by
  obtain ⟨L, hL0, hLn, _, _, hL⟩ := exactly_two_at_simple_first_event hi.1.1 hi.2
  have hleft (n : ℕ) (hn : FreshPrimeEdge a n p) : a n = L := by
    have h := (hz.2.2 n).1
    rw [threshold_eq_prime_of_freshPrimeEdge ha hz hn, firstCritical_nat] at h
    exact ((hL (a n)).mp h).resolve_right (fun he => hn.2.1 (he.symm ▸ dvd_mul_left p L))
  exact ha.strictMono.injective ((hleft i hi.1).trans (hleft j hj.1).symm)

/-- The classical tie bound in its optimizer form. A level with at most
two critical prime-exponent events has at most four maximizing integers. -/
def ClassicalCAMaxMultiplicityBound (B : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ A : Finset ℕ, (∀ n ∈ A, GlobalCAMax ε n) → A.card ≤ B

noncomputable def exceptionalCAEdges (a : ℕ → ℕ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range N).filter (fun i => ¬ ∃ p, SimpleFreshPrimeEdge a i p)

theorem exceptionalCAEdges_card_le {a : ℕ → ℕ} {z : ℕ → ℝ} {B : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hB : ClassicalCAMaxMultiplicityBound B) (N : ℕ) (hN : 2 ≤ z N) :
    (exceptionalCAEdges a N).card ≤ (higherCriticalPairs (z N)).card * B := by
  classical
  let F := exceptionalCAEdges a N
  let G := higherCriticalPairs (z N)
  have hchoose (i : ℕ) (hi : i ∈ F) : ∃ v : ℕ × ℕ,
      v ∈ G ∧ criticalValue v.1 v.2 = firstCritical (z i) := by
    have h := Finset.mem_filter.mp (show i ∈ (Finset.range N).filter _ from hi)
    obtain ⟨p, b, hp, hb, he⟩ := higher_event_of_not_simpleFreshPrimeEdge ha hz h.2
    refine ⟨(p, b), (mem_higherCriticalPairs_iff hN p b).mpr ⟨hp, hb, ?_⟩, he⟩
    rw [he]
    exact firstCritical_antitone (hz.2.1 i) (hz.1 (Finset.mem_range.mp h.1).le)
  let f (i : ℕ) : ℕ × ℕ := if hi : i ∈ F then Classical.choose (hchoose i hi) else (0, 0)
  have hf (i : ℕ) (hi : i ∈ F) : f i ∈ G ∧ criticalValue (f i).1 (f i).2 = firstCritical (z i) := by
    simpa only [f, dite_eq_left hi] using Classical.choose_spec (hchoose i hi)
  change F.card ≤ G.card * B
  have hsum : (∑ _ ∈ G, B) = G.card * B := Finset.sum_const_nat (fun _ _ => rfl)
  rw [Finset.card_eq_sum_card_fiberwise (fun i hi => (hf i hi).1), ← hsum]
  apply Finset.sum_le_sum
  intro v hv
  let S := F.filter (fun i => f i = v)
  have hp := (mem_higherCriticalPairs_iff hN v.1 v.2).mp hv
  have he := criticalValue_pos hp.1 (by omega : 1 ≤ v.2)
  show S.card ≤ B
  rw [← Finset.card_image_of_injective S ha.strictMono.injective]
  apply hB _ he (S.image a)
  intro n hn
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
  have h := Finset.mem_filter.mp hi
  rw [← h.2, (hf i h.1).2]
  exact (hz.2.2 i).1

/-- Only a vanishing fraction of elementary edges fail to introduce a
fresh prime. The count takes place in the complete numerical CA tail. -/
theorem exceptionalCAEdges_density_zero {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ} {B : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hB : ClassicalCAMaxMultiplicityBound B) (hsc : CAThresholdScales a z γ) :
    Tendsto (fun N => ((exceptionalCAEdges a N).card : ℝ) / N) atTop (𝓝 0) := by
  have hzInf : Tendsto z atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_logThreshold_atTop hsc)).congr
      (fun i => Real.exp_log (zero_lt_one.trans (hz.2.1 i)))
  have hcount := (higherCriticalPairs_quantitative_sparsity 1).comp hzInf
  simp only [Function.comp_apply, pow_one] at hcount
  have hscale := ca_threshold_index_asymptotic_of_threshold_scales hz.2.1 hsc
  have hmajor := (hcount.mul hscale).const_mul (B : ℝ)
  simp only [zero_mul, mul_zero] at hmajor
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmajor
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [hzInf.eventually_ge_atTop 2, eventually_ge_atTop (1 : ℕ)] with N hN hN1
  have hcard : ((exceptionalCAEdges a N).card : ℝ) ≤ ((higherCriticalPairs (z N)).card : ℝ) * B := by
    exact_mod_cast exceptionalCAEdges_card_le ha hz hB N hN
  calc
    _ ≤ ((higherCriticalPairs (z N)).card : ℝ) * B / N := div_le_div_of_nonneg_right hcard (by positivity)
    _ = _ := by
      simp only [Function.comp_apply]
      have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
      field_simp [hN0, (zero_lt_one.trans (hz.2.1 N)).ne', (Real.log_pos (hz.2.1 N)).ne']

end CAFrequency
