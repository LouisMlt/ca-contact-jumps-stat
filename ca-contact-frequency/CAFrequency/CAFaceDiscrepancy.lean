module

public import CAFrequency.CAThresholdGapLaw
public import CAFrequency.CAFaceWords
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

open Filter FixedLevelFaithful
open scoped BigOperators Topology

namespace CAFrequency

noncomputable section

theorem ca_of_remove_growing_prime {ε : ℝ} {a b p : ℕ} (hp : Nat.Prime p)
    (ha : GlobalCAMax ε a) (hb : GlobalCAMax ε b) (h : a.factorization p < b.factorization p) :
    GlobalCAMax ε (b / p) := by
  have hl := (globalCAMax_iff_exponent_boundaries ha.1 ha.2.1).mp ha p hp
  have hr := (globalCAMax_iff_exponent_boundaries hb.1 hb.2.1).mp hb p hp
  have hpos : 0 < b.factorization p := by omega
  have hle : ε ≤ criticalValue p (b.factorization p) := hr.2.resolve_left hpos.ne'
  have heq : b.factorization p = a.factorization p + 1 := by
    by_contra hn
    have hlt : a.factorization p + 1 < b.factorization p := by omega
    have hab := criticalValue_antitone_exponent hp (by omega : 1 ≤ a.factorization p + 2)
      (show a.factorization p + 2 ≤ b.factorization p by omega)
    have hlt' := criticalValue_succ_lt hp (by omega : 1 ≤ a.factorization p + 1)
    exact (hle.trans hab).not_gt (hlt'.trans_le hl.1)
  have hd : p ∣ b := by
    by_contra hn
    exact hpos.ne' (Nat.factorization_eq_zero_of_not_dvd hn)
  have hbp : 0 < b / p := Nat.div_pos (Nat.le_of_dvd hb.1 hd) hp.pos
  apply (globalCAMax_iff_exponent_boundaries hbp hb.2.1).mpr
  intro q hq
  rw [Nat.factorization_div hd, hp.factorization, Finsupp.tsub_apply]
  by_cases he : q = p
  · subst q
    rw [Finsupp.single_eq_same, heq, Nat.add_sub_cancel]
    exact hl
  · rw [Finsupp.single_eq_of_ne he, Nat.sub_zero]
    exact (globalCAMax_iff_exponent_boundaries hb.1 hb.2.1).mp hb q hq

private theorem factorization_div_prime_eq_of_ne {b p q : ℕ} (hp : Nat.Prime p)
    (hd : p ∣ b) (hne : q ≠ p) : (b / p).factorization q = b.factorization q := by
  rw [Nat.factorization_div hd, hp.factorization, Finsupp.tsub_apply, Finsupp.single_eq_of_ne hne, Nat.sub_zero]

/-- Each distinct prime in the exact quotient marks its first vertex with
exponent larger than at the left endpoint. Two distinct primes cannot first
increase at the same vertex. Removing one would give an earlier maximizing
integer that still has the increased exponent at the other prime. -/
theorem ca_omega_quotient_le_spacing {a : ℕ → ℕ} {z : ℕ → ℝ} {u v : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z) (huv : u < v)
    (hu : ∃ ε, UniqueCAMax ε (a u)) (hv : ∃ ε, UniqueCAMax ε (a v)) :
    omega (a v / a u) ≤ v - u := by
  classical
  let S := (a v / a u).primeFactors
  have hdiv := unique_ca_divisibility hu hv (ha.strictMono huv).le
  have hq (p : ℕ) (hp : p ∈ S) : (a u).factorization p < (a v).factorization p := by
    obtain ⟨hp', hd, hpos⟩ := Nat.mem_primeFactors.mp hp
    have hf := Nat.Prime.factorization_pos_of_dvd hp' hpos hd
    rw [Nat.factorization_div hdiv, Finsupp.tsub_apply, Nat.sub_pos_iff_lt] at hf
    exact hf
  have hex (p : ℕ) (hp : p ∈ S) : ∃ t, u < t ∧ (a u).factorization p < (a t).factorization p :=
    ⟨v, huv, hq p hp⟩
  let first (p : ℕ) := if hp : p ∈ S then Nat.find (hex p hp) else 0
  have hfirst (p : ℕ) (hp : p ∈ S) : u < first p ∧ (a u).factorization p < (a (first p)).factorization p := by
    simpa only [first, dite_eq_left hp] using Nat.find_spec (hex p hp)
  have hmin (p : ℕ) (hp : p ∈ S) (t : ℕ) (ht : u < t)
      (ht' : (a u).factorization p < (a t).factorization p) : first p ≤ t := by
    simpa only [first, dite_eq_left hp] using Nat.find_min' (hex p hp) ⟨ht, ht'⟩
  rw [← Nat.card_Ioc]
  change S.card ≤ (Finset.Ioc u v).card
  apply Finset.card_le_card_of_injOn first
  · intro p hp
    exact Finset.mem_Ioc.mpr ⟨(hfirst p hp).1, hmin p hp v huv (hq p hp)⟩
  · intro p hp q hq₀ he
    by_contra hn
    let t := first p
    have ht := (hfirst p hp).1
    have ht₀ : t - 1 + 1 = t := by dsimp [t]; omega
    have hpre : (a (t - 1)).factorization p ≤ (a u).factorization p := by
      by_cases h : t - 1 = u
      · rw [h]
      · by_contra! hle
        have ht₁ := hmin p hp (t - 1) (by dsimp [t] at *; omega) hle
        change t ≤ t - 1 at ht₁
        have : u < t := ht
        omega
    have hp' : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    have hpg : (a (t - 1)).factorization p < (a t).factorization p := hpre.trans_lt (hfirst p hp).2
    obtain ⟨hL, hR⟩ := hz.2.2 (t - 1)
    rw [ht₀] at hR
    have hnew := ca_of_remove_growing_prime hp' hL hR hpg
    have hqg : (a u).factorization q < (a t).factorization q := by
      change (a u).factorization q < (a (first p)).factorization q
      rw [he]
      exact (hfirst q hq₀).2
    have hpd : p ∣ a t := by
      by_contra hnd
      rw [Nat.factorization_eq_zero_of_not_dvd hnd] at hpg
      omega
    have hQ : (a u).factorization q < (a t / p).factorization q := by
      rwa [factorization_div_prime_eq_of_ne hp' hpd (Ne.symm hn)]
    have hCA : CA (a t / p) := ⟨_, hnew⟩
    have hAu : a u < a t / p := by
      by_contra! hle
      have hdu := unique_right_ca_divisibility hCA hu hle
      have hu0 : a u ≠ 0 := hu.choose_spec.1.1.ne'
      exact hQ.not_ge (((Nat.factorization_le_iff_dvd hnew.1.ne' hu0).mpr hdu) q)
    obtain ⟨j, hj⟩ := (ha.complete (a t / p)).mp
      ⟨hCA, (tail_state_allowed ha u).2.trans hAu.le⟩
    have hju : u < j := ha.strictMono.lt_iff_lt.mp (hj.symm ▸ hAu)
    have hjt : j < t := ha.strictMono.lt_iff_lt.mp (hj.symm ▸ Nat.div_lt_self hR.1 hp'.one_lt)
    have hqq := hmin q hq₀ j hju (hj.symm ▸ hQ)
    rw [← he] at hqq
    exact (not_lt_of_ge hqq) hjt

theorem ca_spacing_sub_exceptional_le_omega_quotient {a : ℕ → ℕ} {z : ℕ → ℝ} {u v : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z) (huv : u < v)
    (hu : ∃ ε, UniqueCAMax ε (a u)) (hv : ∃ ε, UniqueCAMax ε (a v)) :
    v - u - ((exceptionalCAEdges a v).filter (u ≤ ·)).card ≤ omega (a v / a u) := by
  classical
  let T := Finset.Ico u v
  let G := T.filter (fun i => ∃ p, SimpleFreshPrimeEdge a i p)
  have hchoose (i : ℕ) (hi : i ∈ G) := (Finset.mem_filter.mp hi).2
  let f (i : ℕ) := if hi : i ∈ G then Classical.choose (hchoose i hi) else 0
  have hf (i : ℕ) (hi : i ∈ G) : SimpleFreshPrimeEdge a i (f i) := by
    simpa only [f, dite_eq_left hi] using Classical.choose_spec (hchoose i hi)
  have hG := Finset.filter_subset (s := T) (p := fun i => ∃ p, SimpleFreshPrimeEdge a i p)
  have he : T \ G = (exceptionalCAEdges a v).filter (u ≤ ·) := by
    ext i
    simp only [T, G, exceptionalCAEdges, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_Ico,
      Finset.mem_range]
    tauto
  have hcard := Finset.card_sdiff_of_subset hG
  change (T \ G).card = T.card - G.card at hcard
  rw [he, show T.card = v - u by exact Nat.card_Ico _ _] at hcard
  have hGC : v - u - ((exceptionalCAEdges a v).filter (u ≤ ·)).card = G.card := by
    have := Finset.card_le_card hG
    change G.card ≤ (Finset.Ico u v).card at this
    rw [Nat.card_Ico] at this
    omega
  have hinj : Set.InjOn f (↑G : Set ℕ) := by
    intro i hi j hj hij
    exact simpleFreshPrimeEdge_unique_index ha hz (hf i hi) (hij.symm ▸ hf j hj)
  rw [hGC, ← Finset.card_image_of_injOn hinj]
  have hdiv := unique_ca_divisibility hu hv (ha.strictMono huv).le
  have hq : a v / a u ≠ 0 := (Nat.div_pos (ha.strictMono huv).le hu.choose_spec.1.1).ne'
  apply prime_set_card_le_omega hq
  intro p hp
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
  have hj' := Finset.mem_Ico.mp (hG hj)
  obtain ⟨hprime, hnew, he⟩ := (hf j hj).1
  have hL := unique_left_ca_divisibility hu (tail_state_allowed ha j).1 (ha.strictMono.monotone hj'.1)
  have hR := unique_right_ca_divisibility (tail_state_allowed ha (j + 1)).1 hv
    (ha.strictMono.monotone hj'.2)
  have hd : f j ∣ a (j + 1) := he.symm ▸ dvd_mul_left _ _
  exact ⟨hprime, fresh_prime_dvd_exact_quotient hdiv hprime (hd.trans hR) (fun hp => hnew (hp.trans hL))⟩

def caContactSpacing (c : ℕ → ℕ) (j : ℕ) : ℕ := c (j + 1) - c j

def caPrimeJumpSize (a c : ℕ → ℕ) (j : ℕ) : ℕ := omega (a (c (j + 1)) / a (c j))

def caFaceExceptionalCount (a c : ℕ → ℕ) (j : ℕ) : ℕ :=
  ((exceptionalCAEdges a (c (j + 1))).filter (c j ≤ ·)).card

theorem ca_face_discrepancy {a c : ℕ → ℕ} {z : ℕ → ℝ} {k : ℕ} {α : ℝ}
    (ha : CATailEnumeration a) (hc : CAContactIndices k α a c) (hz : SharedThresholdCoordinates a z)
    (hk : 0 < k) (hα : 0 < α) (hα' : α < 1) (j : ℕ) :
    caPrimeJumpSize a c j ≤ caContactSpacing c j ∧
      caContactSpacing c j - caPrimeJumpSize a c j ≤ caFaceExceptionalCount a c j := by
  have huc (l : ℕ) := contact_unique_of_reference hk hα hα' reference_CA ((hc.complete _).mpr ⟨l, rfl⟩)
  have hlt := hc.strictMono (Nat.lt_succ_self j)
  have h₁ := ca_omega_quotient_le_spacing ha hz hlt (huc j) (huc (j + 1))
  have h₂ := ca_spacing_sub_exceptional_le_omega_quotient ha hz hlt (huc j) (huc (j + 1))
  change caPrimeJumpSize a c j ≤ caContactSpacing c j at h₁
  change caContactSpacing c j - caFaceExceptionalCount a c j ≤ caPrimeJumpSize a c j at h₂
  refine ⟨h₁, ?_⟩
  omega

private theorem intervalMass_exceptional_eq {a : ℕ → ℕ} {u v : ℕ} :
    intervalMass (indicator (fun i => ¬ ∃ p, SimpleFreshPrimeEdge a i p)) u v =
      (((exceptionalCAEdges a v).filter (u ≤ ·)).card : ℝ) := by
  classical
  have he : (Finset.Ico u v).filter (fun i => ¬ ∃ p, SimpleFreshPrimeEdge a i p) =
      (exceptionalCAEdges a v).filter (u ≤ ·) := by
    ext i
    simp only [exceptionalCAEdges, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
    tauto
  have h := Finset.sum_filter (f := fun _ : ℕ => (1 : ℝ))
    (s := Finset.Ico u v) (p := fun i => ¬ ∃ p, SimpleFreshPrimeEdge a i p)
  rw [he, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  refine (Finset.sum_congr rfl fun i _ => ?_).trans h.symm
  by_cases hi : ∃ p, SimpleFreshPrimeEdge a i p <;> simp [indicator, hi]

theorem ca_cumulative_face_exceptional_count {a c : ℕ → ℕ} (hc : StrictMono c) (J : ℕ) :
    (∑ j ∈ Finset.range J, (caFaceExceptionalCount a c j : ℝ)) ≤
      ((exceptionalCAEdges a (c J)).card : ℝ) := by
  let g := indicator (fun i => ¬ ∃ p, SimpleFreshPrimeEdge a i p)
  have hsum : (∑ j ∈ Finset.range J, intervalMass g (c j) (c (j + 1))) = intervalMass g (c 0) (c J) := by
    induction J with
    | zero => simp [intervalMass]
    | succ J ih =>
      rw [Finset.sum_range_succ, ih, ← intervalMass_split g (hc.monotone (Nat.zero_le J))
        (hc.monotone (Nat.le_succ J))]
  calc
    _ = ∑ j ∈ Finset.range J, intervalMass g (c j) (c (j + 1)) :=
      Finset.sum_congr rfl fun _ _ => intervalMass_exceptional_eq.symm
    _ = intervalMass g (c 0) (c J) := hsum
    _ ≤ intervalMass g 0 (c J) := intervalMass_mono_interval (indicator_nonneg _) (Nat.zero_le _) le_rfl
    _ = _ := by rw [intervalMass_exceptional_eq, Finset.filter_true_of_mem fun i _ => Nat.zero_le _]

theorem ca_cumulative_face_discrepancy {a c : ℕ → ℕ} {z : ℕ → ℝ} {k : ℕ} {α : ℝ}
    (ha : CATailEnumeration a) (hc : CAContactIndices k α a c) (hz : SharedThresholdCoordinates a z)
    (hk : 0 < k) (hα : 0 < α) (hα' : α < 1) (J : ℕ) :
    (∑ j ∈ Finset.range J, ((caContactSpacing c j - caPrimeJumpSize a c j : ℕ) : ℝ)) ≤
      ((exceptionalCAEdges a (c J)).card : ℝ) :=
  (Finset.sum_le_sum fun j _ => (Nat.cast_le (α := ℝ)).mpr (ca_face_discrepancy ha hc hz hk hα hα' j).2).trans
    (ca_cumulative_face_exceptional_count hc.strictMono J)

theorem ca_observedContactIndices {a c : ℕ → ℕ} {k : ℕ} {α : ℝ}
    (ha : CATailEnumeration a) (hc : CAContactIndices k α a c) :
    StrictMono (fun j => c j - 1) ∧ ∀ i, Contact k α (a (i + 1)) ↔ ∃ j, c j - 1 = i := by
  have hpos := ca_contact_index_pos ha hc
  refine ⟨?_, fun i => ?_⟩
  · intro j l hjl
    change c j - 1 < c l - 1
    have := hc.strictMono hjl
    have := hpos j
    omega
  · rw [hc.complete]
    constructor <;> rintro ⟨j, hj⟩ <;> exact ⟨j, by have := hpos j; omega⟩

theorem ca_exceptional_face_mean_zero {a c : ℕ → ℕ} {z : ℕ → ℝ} {k B : ℕ} {α γ : ℝ}
    (ha : CATailEnumeration a) (hc : CAContactIndices k α a c) (hz : SharedThresholdCoordinates a z)
    (hB : ClassicalCAMaxMultiplicityBound B) (hsc : CAThresholdScales a z γ)
    (hα : 0 < α)
    (hD : Tendsto (prefixMean (indicator (fun i => Contact k α (a (i + 1))))) atTop (𝓝 α)) :
    Tendsto (prefixMean (fun j => (caFaceExceptionalCount a c j : ℝ))) atTop
      (𝓝 0) := by
  obtain ⟨hc', hp⟩ := ca_observedContactIndices ha hc
  have hratio := (hD.comp hc'.tendsto_atTop).inv₀ hα.ne'
  have hratio' : Tendsto (fun J : ℕ => (c J : ℝ) / J) atTop (𝓝 α⁻¹) := by
    have H := hratio.add (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    simp only [add_zero] at H
    refine H.congr (fun J => ?_)
    change (prefixMean (indicator (fun i => Contact k α (a (i + 1)))) (c J - 1))⁻¹ + (J : ℝ)⁻¹ = _
    rw [contact_density_at_contact hc' hp J, inv_div]
    change ((c J - 1 : ℕ) : ℝ) / J + (J : ℝ)⁻¹ = (c J : ℝ) / J
    rw [Nat.cast_sub (ca_contact_index_pos ha hc J), Nat.cast_one, sub_div, one_div]
    ring
  have hExc := (exceptionalCAEdges_density_zero ha hz hB hsc).comp hc.strictMono.tendsto_atTop
  have hMaj := hExc.mul hratio'
  rw [zero_mul] at hMaj
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hMaj
    (Eventually.of_forall fun _ => by unfold prefixMean; positivity) ?_
  have hpos (J : ℕ) : (c J : ℝ) ≠ 0 := by exact_mod_cast (ca_contact_index_pos ha hc J).ne'
  exact Eventually.of_forall fun J => by
    have hm := mul_le_mul_of_nonneg_left (ca_cumulative_face_exceptional_count (a := a) hc.strictMono J)
      (show 0 ≤ (J : ℝ)⁻¹ by positivity)
    change prefixMean _ J ≤ ((exceptionalCAEdges a (c J)).card : ℝ) / (c J : ℝ) * ((c J : ℝ) / J)
    rw [← mul_div_assoc, div_mul_cancel₀ _ (hpos J)]
    simpa only [prefixMean, mul_comm ((J : ℝ)⁻¹), ← div_eq_mul_inv] using hm

theorem ca_discrepancy_mean_zero {a c : ℕ → ℕ} {z : ℕ → ℝ} {k B : ℕ} {α γ : ℝ}
    (ha : CATailEnumeration a) (hc : CAContactIndices k α a c) (hz : SharedThresholdCoordinates a z)
    (hB : ClassicalCAMaxMultiplicityBound B) (hsc : CAThresholdScales a z γ)
    (hk : 0 < k) (hα : 0 < α) (hα' : α < 1)
    (hD : Tendsto (prefixMean (indicator (fun i => Contact k α (a (i + 1))))) atTop (𝓝 α)) :
    Tendsto (prefixMean (fun j => ((caContactSpacing c j - caPrimeJumpSize a c j : ℕ) : ℝ))) atTop
      (𝓝 0) := by
  refine tendsto_const_nhds.squeeze (ca_exceptional_face_mean_zero ha hc hz hB hsc hα hD)
    (fun _ => by unfold prefixMean; positivity) (fun J => prefixMean_mono (fun j => ?_) J)
  exact_mod_cast (ca_face_discrepancy ha hc hz hk hα hα' j).2

theorem ca_first_moments_of_density {a c : ℕ → ℕ} {z : ℕ → ℝ} {k B : ℕ} {α γ : ℝ}
    (ha : CATailEnumeration a) (hc : CAContactIndices k α a c) (hz : SharedThresholdCoordinates a z)
    (hB : ClassicalCAMaxMultiplicityBound B) (hsc : CAThresholdScales a z γ)
    (hk : 0 < k) (hα : 0 < α) (hα' : α < 1)
    (hD : Tendsto (prefixMean (indicator (fun i => Contact k α (a (i + 1))))) atTop (𝓝 α)) :
    Tendsto (prefixMean (fun j => (caContactSpacing c j : ℝ))) atTop (𝓝 (1 / α)) ∧
      Tendsto (prefixMean (fun j => (caPrimeJumpSize a c j : ℝ))) atTop (𝓝 (1 / α)) := by
  obtain ⟨hc', hp⟩ := ca_observedContactIndices ha hc
  have hL : Tendsto (prefixMean (fun j => (caContactSpacing c j : ℝ))) atTop (𝓝 (1 / α)) := by
    refine (mean_contactSpacing_of_density hc' hp hα hD).congr (fun J => ?_)
    unfold prefixMean
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    unfold caContactSpacing
    change (((c (j + 1) - 1) - (c j - 1) : ℕ) : ℝ) = ((c (j + 1) - c j : ℕ) : ℝ)
    apply congrArg (Nat.cast : ℕ → ℝ)
    have := ca_contact_index_pos ha hc j
    have := ca_contact_index_pos ha hc (j + 1)
    omega
  have hd := ca_discrepancy_mean_zero ha hc hz hB hsc hk hα hα' hD
  refine ⟨hL, ?_⟩
  have h := hL.sub hd
  rw [sub_zero] at h
  refine h.congr (fun J => ?_)
  have he (j : ℕ) := Nat.cast_sub (R := ℝ) (ca_face_discrepancy ha hc hz hk hα hα' j).1
  simp only [he, prefixMean_sub, sub_sub_cancel]

private theorem prefixMean_tendsto_add_offset {f : ℕ → ℝ} {a : ℝ}
    (h : Tendsto (prefixMean f) atTop (𝓝 a)) (j : ℕ) :
    Tendsto (prefixMean (fun i => f (i + j))) atTop (𝓝 a) := by
  have ho : Tendsto (fun N => N + j) atTop atTop :=
    tendsto_atTop_mono (fun N => Nat.le_add_right N j) tendsto_id
  have hN := tendsto_natCast_atTop_atTop (R := ℝ)
  have hratio : Tendsto (fun N : ℕ => ((N + j : ℕ) : ℝ) / N) atTop (𝓝 1) := by
    have H := ((tendsto_inv_atTop_zero.comp hN).const_mul (j : ℝ)).const_add 1
    simp only [mul_zero, add_zero] at H
    refine H.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN'
    have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    simp only [Nat.cast_add, Function.comp_apply]
    field_simp [hN0]
  have H := (hratio.mul (h.comp ho)).sub
    (tendsto_const_nhds.div_atTop hN (a := ∑ x ∈ Finset.range j, f x))
  simp only [one_mul, sub_zero] at H
  refine H.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN'
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hNj : ((N + j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show N + j ≠ 0 by omega)
  simp only [Function.comp_apply, prefixMean, add_comm N j, Finset.sum_range_add]
  have hNj' : ((j + N : ℕ) : ℝ) ≠ 0 := by simpa only [add_comm j N] using hNj
  field_simp [hN0, hNj']
  ring

private theorem prefixMean_word_of_vanishing_mean_discrepancy
    {L W : ℕ → ℕ} {r : ℕ} {p q : ℕ → Prop}
    (hWL : ∀ i, W i ≤ L i)
    (hd : Tendsto (prefixMean (fun i => ((L i - W i : ℕ) : ℝ))) atTop (𝓝 0))
    (hword : ∀ i, (∀ j : Fin r, W (i + j.val) = L (i + j.val)) → (p i ↔ q i))
    {a : ℝ} (hL : Tendsto (prefixMean (indicator q)) atTop (𝓝 a)) :
    Tendsto (prefixMean (indicator p)) atTop (𝓝 a) := by
  classical
  let d (i : ℕ) : ℝ := ((L i - W i : ℕ) : ℝ)
  have hp (i : ℕ) : |indicator p i - indicator q i| ≤ ∑ j : Fin r, d (i + j.val) := by
    by_cases h : ∀ j : Fin r, W (i + j.val) = L (i + j.val)
    · have he := hword i h
      have he' : indicator p i = indicator q i := by
        by_cases hq : q i
        · simp [indicator, hq, he.mpr hq]
        · have hn : ¬ p i := fun hp => hq (he.mp hp)
          simp [indicator, hq, hn]
      simp only [he', sub_self, abs_zero]
      exact Finset.sum_nonneg fun (j : Fin r) _ => (show (0 : ℝ) ≤ d (i + j.val) from Nat.cast_nonneg _)
    · push Not at h
      obtain ⟨j, hj⟩ := h
      have hpos : (1 : ℝ) ≤ d (i + j.val) := by
        have h := hWL (i + j.val)
        unfold d
        exact_mod_cast (show 1 ≤ L (i + j.val) - W (i + j.val) by omega)
      have hsum := Finset.single_le_sum (f := fun j : Fin r => d (i + j.val))
        (fun j _ => (show (0 : ℝ) ≤ d (i + j.val) from Nat.cast_nonneg _)) (Finset.mem_univ j)
      refine le_trans (abs_le.mpr ⟨?_, ?_⟩) (hpos.trans hsum) <;>
        linarith only [indicator_nonneg p i, indicator_nonneg q i, indicator_le_one p i, indicator_le_one q i]
  have hs : Tendsto (prefixMean (fun i => ∑ j : Fin r, d (i + j.val))) atTop (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.univ : Finset (Fin r))
      (fun (j : Fin r) _ => prefixMean_tendsto_add_offset hd j.val)
    simp only [Finset.sum_const_zero] at h
    exact h.congr (fun N => by unfold prefixMean; rw [Finset.sum_comm, Finset.mul_sum])
  have ht : Tendsto (fun N => |prefixMean (indicator p) N - prefixMean (indicator q) N|) atTop (𝓝 0) := by
    refine tendsto_const_nhds.squeeze hs (fun _ => abs_nonneg _) (fun N => ?_)
    refine le_trans ?_ (prefixMean_mono hp N)
    rw [← prefixMean_sub]
    unfold prefixMean
    rw [abs_mul, abs_of_nonneg (show 0 ≤ (N : ℝ)⁻¹ by positivity)]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
  simpa only [add_zero, add_sub_cancel] using hL.add ((tendsto_zero_iff_abs_tendsto_zero _).mpr ht)

theorem joint_nat_word_of_vanishing_mean_discrepancy {L W : ℕ → ℕ} {r : ℕ} (n : Fin r → ℕ)
    (hWL : ∀ i, W i ≤ L i)
    (hd : Tendsto (prefixMean (fun i => ((L i - W i : ℕ) : ℝ))) atTop (𝓝 0)) {a : ℝ}
    (hL : Tendsto (prefixMean (indicator (fun i => ∀ j : Fin r, L (i + j.val) = n j + 1))) atTop (𝓝 a)) :
    Tendsto (prefixMean (indicator (fun i => ∀ j : Fin r, W (i + j.val) = n j + 1))) atTop (𝓝 a) :=
  prefixMean_word_of_vanishing_mean_discrepancy (r := r) hWL hd (fun _ h => by simp only [h]) hL

/-- The limit for the paired words is supported on equal spacing and jump words. -/
theorem coupled_nat_words_of_vanishing_mean_discrepancy {L W : ℕ → ℕ} {r : ℕ}
    (n m : Fin r → ℕ) (hWL : ∀ i, W i ≤ L i)
    (hd : Tendsto (prefixMean (fun i => ((L i - W i : ℕ) : ℝ))) atTop (𝓝 0)) {a : ℝ}
    (hL : Tendsto (prefixMean (indicator (fun i => ∀ j : Fin r, L (i + j.val) = n j + 1))) atTop (𝓝 a)) :
    Tendsto (prefixMean (indicator (fun i => ∀ j : Fin r,
      L (i + j.val) = n j + 1 ∧ W (i + j.val) = m j + 1))) atTop
      (𝓝 (if n = m then a else 0)) := by
  by_cases h : n = m
  · subst m
    rw [ite_eq_left rfl]
    exact prefixMean_word_of_vanishing_mean_discrepancy (r := r) hWL hd (fun _ he => by simp only [he, and_self]) hL
  · rw [ite_eq_right h]
    apply prefixMean_word_of_vanishing_mean_discrepancy (r := r) hWL hd (q := fun _ => False)
    · intro i he
      simp only [iff_false]
      intro hh
      apply h
      funext j
      exact Nat.add_right_cancel ((hh j).1.symm.trans ((he j).symm.trans (hh j).2))
    · have hzero : prefixMean (indicator (fun _ => False)) = fun _ => 0 := by
        funext N
        simp [prefixMean, indicator]
      rw [hzero]
      exact tendsto_const_nhds

theorem ca_prime_zero_skip_frequency_of_spacing {a c : ℕ → ℕ} {β : ℝ}
    (ha : CATailEnumeration a) (hc : StrictMono c)
    (hE : Tendsto (prefixMean (fun j => (caFaceExceptionalCount a c j : ℝ))) atTop (𝓝 0))
    (hL : Tendsto (prefixMean (indicator (fun j => caContactSpacing c j = 1))) atTop (𝓝 β)) :
    Tendsto (prefixMean (indicator (fun j => caContactSpacing c j = 1 ∧
      Nat.Prime (a (c (j + 1)) / a (c j))))) atTop (𝓝 β) := by
  classical
  let p (j : ℕ) := caContactSpacing c j = 1
  let q (j : ℕ) := p j ∧ Nat.Prime (a (c (j + 1)) / a (c j))
  have hpos (j : ℕ) : 0 ≤ indicator p j - indicator q j := by
    by_cases h : q j
    · simp [indicator, h, h.1]
    · simpa only [indicator, h, ite_false, sub_zero] using indicator_nonneg p j
  have hle (j : ℕ) : indicator p j - indicator q j ≤ (caFaceExceptionalCount a c j : ℝ) := by
    by_cases h : p j
    · by_cases hQ : q j
      · simp [indicator, h, hQ]
      · have hje : ¬ ∃ p, SimpleFreshPrimeEdge a (c j) p := by
          rintro ⟨q₀, hp⟩
          have hnext : c (j + 1) = c j + 1 := by
            have ht := hc (Nat.lt_succ_self j)
            unfold p caContactSpacing at h
            omega
          have ha0 : 0 < a (c j) := by have := (tail_state_allowed ha (c j)).2; omega
          apply hQ
          refine ⟨h, ?_⟩
          rw [hnext, hp.1.2.2, Nat.mul_comm, Nat.mul_div_cancel _ ha0]
          exact hp.1.1
        have hmem : c j ∈ (exceptionalCAEdges a (c (j + 1))).filter (c j ≤ ·) := by
          simp only [exceptionalCAEdges, Finset.mem_filter, Finset.mem_range]
          exact ⟨⟨hc (Nat.lt_succ_self _), hje⟩, le_rfl⟩
        have hone : (1 : ℝ) ≤ (caFaceExceptionalCount a c j : ℝ) := by
          unfold caFaceExceptionalCount
          exact_mod_cast (Finset.card_pos.mpr ⟨_, hmem⟩)
        simpa only [indicator, h, hQ, ite_true, ite_false, sub_zero] using hone
    · have hQ : ¬ q j := fun hj => h hj.1
      simp [indicator, h, hQ]
  have hp0 (N : ℕ) : 0 ≤ prefixMean (fun j => indicator p j - indicator q j) N := by
    simpa only [prefixMean, Finset.sum_const_zero, mul_zero] using prefixMean_mono hpos N
  have h := (tendsto_const_nhds.squeeze hE hp0 (prefixMean_mono hle)).congr
    (fun N => prefixMean_sub (indicator p) (indicator q) N)
  change Tendsto (prefixMean (indicator p)) atTop (𝓝 β) at hL
  simpa only [sub_zero, sub_sub_cancel] using hL.sub h

end

end CAFrequency
