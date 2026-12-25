import PaperIII.SharpThresholdCount
import Mathlib.NumberTheory.Chebyshev

/-! The index and log-state errors in Lemma 1. The endpoint arguments
use the exponent inequalities and therefore include intermediate tied states. -/
open CAFrequency FixedLevelFaithful Filter
open scoped BigOperators Topology
namespace PaperIII
noncomputable section

private theorem prime_le_coordinate {n p : ℕ} {x : ℝ} (hx : 1 < x)
    (hn : GlobalCAMax (firstCritical x) n) (hp : p.Prime) (hd : p ∣ n) :
    (p : ℝ) ≤ x := by
  have h := (globalCAMax_iff_exponent_boundaries hn.1 hn.2.1).mp hn p hp
  have he := hp.factorization_pos_of_dvd hn.1.ne' hd
  have h' := (h.2.resolve_left he.ne').trans
    (criticalValue_antitone_exponent hp (by decide : 1 ≤ 1) he)
  rw [← firstCritical_nat] at h'
  exact le_of_not_gt (fun hl => (firstCritical_strictAnti hx hl).not_ge h')

private theorem coordinate_le_missing_prime {n p : ℕ} {x : ℝ}
    (hn : GlobalCAMax (firstCritical x) n) (hp : p.Prime) (hd : ¬ p ∣ n) :
    x ≤ (p : ℝ) := by
  have h := ((globalCAMax_iff_exponent_boundaries hn.1 hn.2.1).mp hn p hp).1
  rw [Nat.factorization_eq_zero_of_not_dvd hd,zero_add,← firstCritical_nat] at h
  exact le_of_not_gt (fun hl => (firstCritical_strictAnti (by exact_mod_cast hp.one_lt) hl).not_ge h)

private theorem primeFactors_subset_primesLE {n : ℕ} {x : ℝ} (hx : 1 < x)
    (hn : GlobalCAMax (firstCritical x) n) : n.primeFactors ⊆ Nat.primesLE ⌊x⌋₊ := by
  intro p hp
  obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.mem_primesLE.mpr
    ⟨(Nat.le_floor_iff (by linarith)).mpr (prime_le_coordinate hx hn hp' hd),hp'⟩

private theorem missing_primes_card_le_one {n : ℕ} {x : ℝ} (hx : 1 < x)
    (hn : GlobalCAMax (firstCritical x) n) :
    (Nat.primesLE ⌊x⌋₊ \ n.primeFactors).card ≤ 1 := by
  have H (p : ℕ) (hp : p ∈ Nat.primesLE ⌊x⌋₊ \ n.primeFactors) : (p : ℝ) = x := by
    obtain ⟨hp,hm⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hpx,hprime⟩ := Nat.mem_primesLE.mp hp
    have hd : ¬ p ∣ n := fun h => hm (Nat.mem_primeFactors.mpr ⟨hprime,h,hn.1.ne'⟩)
    exact le_antisymm ((by exact_mod_cast hpx : (p : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans
      (Nat.floor_le (by linarith))) (coordinate_le_missing_prime hn hprime hd)
  exact Finset.card_le_one.mpr (fun p hp q hq => by exact_mod_cast (H p hp).trans (H q hq).symm)

private theorem prime_entry_before {a : ℕ → ℕ} {z : ℕ → ℝ} (hz : SharedThresholdCoordinates a z)
    {p : ℕ} (hp : p.Prime) (h0 : ¬ p ∣ a 0) (N : ℕ) (hn : p ∣ a N) :
    ∃ j < N, z j = (p : ℝ) := by
  induction N with
  | zero => exact (h0 hn).elim
  | succ N ih =>
    by_cases h : p ∣ a N
    · obtain ⟨j,hj,hzj⟩ := ih h
      exact ⟨j,hj.trans (Nat.lt_succ_self _),hzj⟩
    · exact ⟨N,Nat.lt_succ_self _,le_antisymm
        (coordinate_le_missing_prime (hz.2.2 N).1 hp h)
        (prime_le_coordinate (hz.2.1 N) (hz.2.2 N).2 hp hn)⟩

/-- Two-sided comparison between the numerical edge count and prime
count at its coordinate. A fresh prime entering through a tied edge still
has the edge's coordinate, even if the numerical quotient is not a prime. -/
theorem ca_index_count_comparison {a : ℕ → ℕ} {z : ℕ → ℝ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z) (N : ℕ) :
    N ≤ Nat.primeCounting ⌊z N⌋₊+(exceptionalCAEdges a N).card ∧
      Nat.primeCounting ⌊z N⌋₊ ≤ N+(a 0).primeFactors.card+1 := by
  classical
  let G := Nat.primesLE ⌊z N⌋₊
  let F := (a N).primeFactors
  let F₀ := (a 0).primeFactors
  let W := (Finset.range N).filter (fun j => ∃ p, SimpleFreshPrimeEdge a j p)
  let choosePrime (i : ℕ) := if h : ∃ p, SimpleFreshPrimeEdge a i p then h.choose else 0
  have hprime (i : ℕ) (hi : i ∈ W) : SimpleFreshPrimeEdge a i (choosePrime i) := by
    have h := (Finset.mem_filter.mp hi).2
    simpa only [choosePrime,dite_eq_left h] using h.choose_spec
  have hW : W.card ≤ G.card := Finset.card_le_card_of_injOn choosePrime
    (by
      intro i hi
      have h := hprime i hi
      have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      refine Nat.mem_primesLE.mpr ⟨(Nat.le_floor_iff (by linarith [hz.2.1 N])).mpr ?_,h.1.1⟩
      rw [← threshold_eq_prime_of_freshPrimeEdge ha hz h.1]
      exact hz.1 hlt.le)
    (by
      intro i hi j hj hij
      exact simpleFreshPrimeEdge_unique_index ha hz (hprime i hi) (hij ▸ hprime j hj))
  have hsum : W.card+(exceptionalCAEdges a N).card = N := by
    simpa only [W,exceptionalCAEdges,Finset.card_range] using
      Finset.card_filter_add_card_filter_not (s := Finset.range N)
        (p := fun j => ∃ p, SimpleFreshPrimeEdge a j p)
  rw [← Nat.primesLE_card_eq_primeCounting]
  refine ⟨show N ≤ G.card+(exceptionalCAEdges a N).card by omega,?_⟩
  have hn := (hz.2.2 N).1
  have hn₀ := (hz.2.2 0).1
  have hentry (p : ℕ) (hp : p ∈ F \ F₀) : ∃ j < N, z j = (p : ℝ) := by
    obtain ⟨hp,hm⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hprime,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact prime_entry_before hz hprime
      (fun hh => hm (Nat.mem_primeFactors.mpr ⟨hprime,hh,hn₀.1.ne'⟩)) N hd
  let entry (p : ℕ) := if h : ∃ j < N, z j = (p : ℝ) then h.choose else 0
  have hentry' (p : ℕ) (hp : p ∈ F \ F₀) : entry p < N ∧ z (entry p) = (p : ℝ) := by
    simpa only [entry,dite_eq_left (hentry p hp)] using (hentry p hp).choose_spec
  have hc : (F \ F₀).card ≤ N := by
    rw [← Finset.card_range N]
    exact Finset.card_le_card_of_injOn entry
      (fun p hp => Finset.mem_range.mpr (hentry' p hp).1)
      (by
        intro p hp q hq he
        have H := (hentry' p hp).2.symm.trans ((congrArg z he).trans (hentry' q hq).2)
        exact_mod_cast H)
  have hc' : F.card ≤ N+F₀.card :=
    Finset.card_le_card_sdiff_add_card.trans (Nat.add_le_add_right hc _)
  have he := Finset.card_sdiff_add_card_eq_card (primeFactors_subset_primesLE (hz.2.1 N) hn)
  have hm := missing_primes_card_le_one (hz.2.1 N) hn
  change (G \ F).card+F.card = G.card at he
  change (G \ F).card ≤ 1 at hm
  change G.card ≤ N+F₀.card+1
  omega

theorem ca_index_prime_count_sharp_error {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ} {B : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hB : ClassicalCAMaxMultiplicityBound B) (hsc : CAThresholdScales a z γ)
    (hpnt : PrimeCountingAsymptotic) :
    ∀ᶠ i in atTop, |((i+1 : ℕ) : ℝ)-(Nat.primeCounting ⌊z i⌋₊ : ℝ)| ≤
      (12*B)*Real.sqrt (z i)/Real.log (z i)+((a 0).primeFactors.card : ℝ)+1 := by
  filter_upwards [ca_exceptional_edges_sharp_bound ha hz hB hsc hpnt] with i hi
  obtain ⟨hL,hU⟩ := ca_index_count_comparison ha hz i
  have hL' := (Nat.cast_le (α := ℝ)).mpr hL
  have hU' := (Nat.cast_le (α := ℝ)).mpr hU
  have hpos : 0 ≤ (12*(B : ℝ))*Real.sqrt (z i)/Real.log (z i) :=
    div_nonneg (by positivity) (Real.log_pos (hz.2.1 i)).le
  push_cast at hL' hU' ⊢
  exact abs_le.mpr ⟨by linarith only [hU',hpos],by linarith only [hL',hi,Nat.cast_nonneg (α := ℝ) (a 0).primeFactors.card]⟩

/-- The extra exponent occurrences are counted individually, including
those already active at the shared boundary parameter. -/
private theorem ca_higher_exponent_count {n : ℕ} {x : ℝ} (hx : 2 ≤ x)
    (hn : GlobalCAMax (firstCritical x) n) :
    (∑ p ∈ n.primeFactors, (n.factorization p-1)) ≤ (higherCriticalPairs x).card := by
  classical
  let D (p : ℕ) : Finset (ℕ × ℕ) := (Finset.Icc 2 (n.factorization p)).map
    ⟨fun b => (p,b),fun _ _ h => congrArg Prod.snd h⟩
  have hD : ((n.primeFactors : Finset ℕ) : Set ℕ).PairwiseDisjoint D := by
    intro p _ q _ hpq
    refine Finset.disjoint_left.mpr fun w hwp hwq => hpq ?_
    obtain ⟨b,_,rfl⟩ := Finset.mem_map.mp hwp
    obtain ⟨b',_,he⟩ := Finset.mem_map.mp hwq
    exact (congrArg Prod.fst he).symm
  have he : (n.primeFactors.biUnion D).card = ∑ p ∈ n.primeFactors, (n.factorization p-1) := by
    rw [Finset.card_biUnion hD]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [D,Finset.card_map,Nat.card_Icc]
    omega
  rw [← he]
  apply Finset.card_le_card
  intro w hw
  obtain ⟨p,hp,hw⟩ := Finset.mem_biUnion.mp hw
  obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp hw
  obtain ⟨hb₁,hb₂⟩ := Finset.mem_Icc.mp hb
  have hprime := Nat.prime_of_mem_primeFactors hp
  have h := ((globalCAMax_iff_exponent_boundaries hn.1 hn.2.1).mp hn p hprime).2
  exact (mem_higherCriticalPairs_iff hx p b).mpr ⟨hprime,hb₁,
    (h.resolve_left (by omega)).trans (criticalValue_antitone_exponent hprime (by omega) hb₂)⟩

theorem ca_time_chebyshev_compare {n : ℕ} {x : ℝ} (hx : 2 ≤ x)
    (hn : GlobalCAMax (firstCritical x) n) :
    |Real.log (n : ℝ)-Chebyshev.theta x| ≤ ((higherCriticalPairs x).card+1 : ℕ)*Real.log x := by
  let G := Nat.primesLE ⌊x⌋₊
  let F := n.primeFactors
  have hx1 : 1 < x := by linarith
  have hlx := Real.log_pos hx1
  have hsubset : F ⊆ G := primeFactors_subset_primesLE hx1 hn
  have hdiff : (G \ F).card ≤ 1 := missing_primes_card_le_one hx1 hn
  have hw (p : ℕ) (hp : p ∈ G) : 0 ≤ Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ Real.log x := by
    obtain ⟨hp',hprime⟩ := Nat.mem_primesLE.mp hp
    have h₁ : 1 < (p : ℝ) := by exact_mod_cast hprime.one_lt
    have h₂ : (p : ℝ) ≤ x :=
      (by exact_mod_cast hp' : (p : ℝ) ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le (by linarith))
    exact ⟨(Real.log_pos h₁).le,Real.log_le_log (zero_lt_one.trans h₁) h₂⟩
  have hmiss : 0 ≤ ∑ p ∈ G \ F, Real.log (p : ℝ) :=
    Finset.sum_nonneg fun p hp => (hw p (Finset.mem_sdiff.mp hp).1).1
  have hmiss' : (∑ p ∈ G \ F, Real.log (p : ℝ)) ≤ Real.log x := by
    calc
      _ ≤ ∑ _p ∈ G \ F, Real.log x :=
        Finset.sum_le_sum fun p hp => (hw p (Finset.mem_sdiff.mp hp).1).2
      _ ≤ _ := by
        rw [Finset.sum_const,nsmul_eq_mul]
        simpa using mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr hdiff) hlx.le
  have hdecomp : (∑ p ∈ G \ F, Real.log (p : ℝ))+(∑ p ∈ F, Real.log (p : ℝ)) = Chebyshev.theta x := by
    rw [Finset.sum_sdiff hsubset,Chebyshev.theta_eq_sum_primesLE]
  have hextra : 0 ≤ ∑ p ∈ F, ((n.factorization p-1 : ℕ) : ℝ)*Real.log (p : ℝ) :=
    Finset.sum_nonneg fun p hp => mul_nonneg (Nat.cast_nonneg _) (hw p (hsubset hp)).1
  have hextra' : (∑ p ∈ F, ((n.factorization p-1 : ℕ) : ℝ)*Real.log (p : ℝ)) ≤
      ((higherCriticalPairs x).card : ℝ)*Real.log x := by
    calc
      _ ≤ ∑ p ∈ F, ((n.factorization p-1 : ℕ) : ℝ)*Real.log x :=
        Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hw p (hsubset hp)).2 (Nat.cast_nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_mul,← Nat.cast_sum]
        exact mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).mpr (ca_higher_exponent_count hx hn)) hlx.le
  have hlog : Real.log (n : ℝ) = (∑ p ∈ F, ((n.factorization p-1 : ℕ) : ℝ)*Real.log (p : ℝ))+
      (∑ p ∈ F, Real.log (p : ℝ)) := by
    rw [Real.log_nat_eq_sum_factorization,← Finset.sum_add_distrib]
    change (∑ p ∈ F, (n.factorization p : ℝ)*Real.log (p : ℝ)) = _
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨hprime,hd,hn₀⟩ := Nat.mem_primeFactors.mp hp
    rw [Nat.cast_sub (hprime.factorization_pos_of_dvd hn₀ hd),Nat.cast_one]
    ring
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
  have hnonneg : 0 ≤ ((higherCriticalPairs x).card : ℝ)*Real.log x :=
    mul_nonneg (Nat.cast_nonneg _) hlx.le
  exact abs_le.mpr ⟨by linarith only [hlog,hdecomp,hextra,hmiss',hnonneg],
    by linarith only [hlog,hdecomp,hextra',hmiss,hlx]⟩

theorem ca_time_chebyshev_sharp_error {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ}
    (hz : SharedThresholdCoordinates a z) (hsc : CAThresholdScales a z γ)
    (hpnt : PrimeCountingAsymptotic) :
    ∀ᶠ i in atTop, |time a i-Chebyshev.theta (z i)| ≤ 13*Real.sqrt (z i) := by
  have htop := tendsto_threshold_atTop hz hsc
  have hh := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).def
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [htop.eventually_ge_atTop 2,htop.eventually (higherCriticalPairs_sharp_card_bound hpnt),
    htop.eventually hh] with i hi hcard hlog
  let x := z i
  have hpos : 0 < Real.log x := Real.log_pos (hz.2.1 i)
  have hlog' : Real.log x ≤ Real.sqrt x := by
    refine (le_abs_self (Real.log (z i))).trans ?_
    simpa only [Function.comp_apply,Real.norm_eq_abs,one_mul,
      ← Real.sqrt_eq_rpow,abs_of_nonneg (Real.sqrt_nonneg _)] using hlog
  have hcrd : ((higherCriticalPairs x).card : ℝ)*Real.log x ≤ 12*Real.sqrt x :=
    (le_div_iff₀ hpos).mp hcard
  exact (ca_time_chebyshev_compare hi (hz.2.2 i).1).trans (by
    simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    linarith only [hcrd,hlog'])

end
end PaperIII
