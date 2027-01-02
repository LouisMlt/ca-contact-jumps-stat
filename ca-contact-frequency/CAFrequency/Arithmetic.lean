module

public import CAFrequency.Shielding
public import CAReference
public import CAContactUniqueness
public import CASublinearGrowth
public import Mathlib.Data.Nat.Nth

@[expose] public section


open FixedLevelFaithful

namespace CAFrequency

noncomputable section

/-- All CA maximizers at or above the reference, with all ties retained. -/
structure CATailEnumeration (a : ℕ → ℕ) : Prop where
  strictMono : StrictMono a
  reference : a 0 = 55440
  complete : ∀ n, D n ↔ ∃ i, a i = n

/-- Contact indices in the exact CA enumeration. -/
structure CAContactIndices (k : ℕ) (α : ℝ) (a c : ℕ → ℕ) : Prop where
  strictMono : StrictMono c
  complete : ∀ i, Contact k α (a i) ↔ ∃ j, c j = i

theorem ca_enumerations_exist {k : ℕ} {α : ℝ}
    (hk : 1 ≤ k) (hα : 0 < α) (hα' : α < 1) :
    ∃ a c : ℕ → ℕ, CATailEnumeration a ∧ CAContactIndices k α a c := by
  classical
  obtain ⟨b, hb, _⟩ := unconditional_contact_enumeration_and_divisibility hk hα hα'
  have hinf : (Set.ofPred D).Infinite := (Set.infinite_range_of_injective hb.1.injective).mono
    (fun n hn => ((hb.2 n).mpr hn).2.1)
  let a := Nat.nth D
  have ha : CATailEnumeration a := by
    refine ⟨Nat.nth_strictMono hinf, ?_, ?_⟩
    · change Nat.nth D 0 = 55440
      rw [Nat.nth_zero_of_exists (show ∃ n, D n from ⟨55440, reference_CA, le_rfl⟩)]
      exact (Nat.find_eq_iff _).mpr ⟨⟨reference_CA, le_rfl⟩, fun n hn h => (not_lt_of_ge h.2) hn⟩
    · intro n
      change n ∈ Set.ofPred D ↔ n ∈ Set.range a
      rw [Nat.range_nth_of_infinite hinf]
  have hex (j : ℕ) : ∃ i, a i = b j := (ha.complete _).mp (((hb.2 _).mpr ⟨j, rfl⟩).2.1)
  choose c hval using hex
  refine ⟨a, c, ha, ⟨?_, fun i => ?_⟩⟩
  · intro j l h
    exact ha.strictMono.lt_iff_lt.mp (by rw [hval, hval]; exact hb.1 h)
  · rw [hb.2]
    exact exists_congr (fun j => by rw [← hval j, ha.strictMono.injective.eq_iff])

def caX (α : ℝ) (a : ℕ → ℕ) (i : ℕ) : ℝ := X α (a i)

def caY (k : ℕ) (a : ℕ → ℕ) (i : ℕ) : ℝ := Y k (a i)

def caSlope (k : ℕ) (α : ℝ) (a : ℕ → ℕ) : ℕ → ℝ := edgeSlope (caX α a) (caY k a)

theorem tail_state_allowed {a : ℕ → ℕ} (ha : CATailEnumeration a) (i : ℕ) : D (a i) :=
  (ha.complete _).mpr ⟨i, rfl⟩

theorem caX_strictMono {a : ℕ → ℕ} (ha : CATailEnumeration a) {α : ℝ} (hα : 0 < α) :
    StrictMono (caX α a) := by
  intro i j hij
  have hi := (tail_state_allowed ha i).2
  exact X_lt_of_lt (by omega) (ha.strictMono hij) hα

theorem support_contact_equivalence {a : ℕ → ℕ} (ha : CATailEnumeration a)
    {k i : ℕ} {α : ℝ} (hi : 0 < i) :
    IsContact (caX α a) (caY k a) i ↔ Contact k α (a i) := by
  constructor
  · rintro ⟨s, hs, h⟩
    refine ⟨?_, tail_state_allowed ha i, s, hs, ?_⟩
    · rw [← ha.reference]
      exact ne_of_gt (ha.strictMono hi)
    · intro n hn
      obtain ⟨j, rfl⟩ := (ha.complete _).mp hn
      have hh := h j
      change Y k (a j) ≤ Y k (a i) + (X α (a j) - X α (a i)) * s at hh
      linarith only [hh]
  · rintro ⟨_, _, s, hs, h⟩
    refine ⟨s, hs, fun j => ?_⟩
    have hh := h (a j) (tail_state_allowed ha j)
    change Y k (a j) ≤ Y k (a i) + (X α (a j) - X α (a i)) * s
    linarith only [hh]

theorem ca_contact_index_pos {a c : ℕ → ℕ} {k : ℕ} {α : ℝ}
    (ha : CATailEnumeration a) (hc : CAContactIndices k α a c) (j : ℕ) : 0 < c j := by
  have hn := ((hc.complete (c j)).mpr ⟨j, rfl⟩).1
  by_contra hh
  have he : c j = 0 := by omega
  exact hn (he.symm ▸ ha.reference)

theorem ca_adjacentContacts {a c : ℕ → ℕ} {k : ℕ} {α : ℝ}
    (ha : CATailEnumeration a) (hc : CAContactIndices k α a c) (j : ℕ) :
    AdjacentContacts (caX α a) (caY k a) (c j) (c (j+1)) := by
  refine ⟨hc.strictMono (Nat.lt_succ_self j), ?_, ?_, ?_⟩
  · exact (support_contact_equivalence ha (ca_contact_index_pos ha hc j)).mpr
      ((hc.complete _).mpr ⟨j, rfl⟩)
  · exact (support_contact_equivalence ha (ca_contact_index_pos ha hc (j + 1))).mpr
      ((hc.complete _).mpr ⟨j + 1, rfl⟩)
  · intro i hli hri h
    have hi : 0 < i := by omega
    obtain ⟨l, rfl⟩ := (hc.complete i).mp ((support_contact_equivalence ha hi).mp h)
    have hl : j < l := hc.strictMono.lt_iff_lt.mp hli
    have hr : l < j + 1 := hc.strictMono.lt_iff_lt.mp hri
    omega

theorem ca_edgeMassTight_of_windowDeficits {a c : ℕ → ℕ} {g : ℕ → ℝ}
    {k : ℕ} {α β η : ℝ} (hα : 0 < α) (ha : CATailEnumeration a)
    (hc : CAContactIndices k α a c) (hg : ∀ i, 0 ≤ g i) (hη : 0 ≤ η) (hβη : β < η)
    (hrev : LongReversalsCrowded (caSlope k α a) g β)
    (hdef : WindowDeficitsSmall g η) : EdgeMassTight c :=
  edgeMassTight_of_windowDeficits (caX_strictMono ha hα) hc.strictMono
    (ca_adjacentContacts ha hc) hg hη hβη hrev hdef

theorem ca_positive_contact_density_of_deficits {a c : ℕ → ℕ} {g : ℕ → ℝ}
    {k : ℕ} {α β η : ℝ} (hα : 0 < α) (ha : CATailEnumeration a)
    (hc : CAContactIndices k α a c) (hg : ∀ i, 0 ≤ g i) (hη : 0 ≤ η) (hβη : β < η)
    (hrev : LongReversalsCrowded (caSlope k α a) g β)
    (hdef : WindowDeficitsSmall g η) : PositiveLowerFrequency (fun i => Contact k α (a i)) :=
  positiveFrequency_mono (fun i hi => (hc.complete i).mpr hi)
    (positive_contact_density_of_tight hc.strictMono
      (ca_edgeMassTight_of_windowDeficits hα ha hc hg hη hβη hrev hdef))

/-- A rising block with an explicit set of fresh prime factors at its far endpoint.
Only the endpoint information is used for the jump bound. -/
def RisingPrimeCandidate (k : ℕ) (α : ℝ) (a : ℕ → ℕ) (M i : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧
    (∀ j, i ≤ j → j + 1 < i + m → caSlope k α a j < caSlope k α a (j + 1)) ∧
    ∃ S : Finset ℕ, M ≤ S.card ∧ ∀ p ∈ S, Nat.Prime p ∧ p ∣ a (i + m) ∧ ¬p ∣ a i

/-- Endpoint-tagged candidates follow from literal consecutive prime transitions. -/
theorem risingPrimeCandidate_of_steps {a : ℕ → ℕ} {k M i m : ℕ} {α : ℝ}
    (hm : 0 < m) (hM : M ≤ m) (p : Fin m → ℕ) (hp : ∀ r, Nat.Prime (p r))
    (hd : Function.Injective p) (hnew : ∀ r, ¬ p r ∣ a i)
    (hstep : ∀ r : Fin m, a (i + (r.val + 1)) = a (i + r.val) * p r)
    (hs : ∀ j, i ≤ j → j + 1 < i + m → caSlope k α a j < caSlope k α a (j + 1)) :
    RisingPrimeCandidate k α a M i := by
  classical
  have hdiv {s t : ℕ} (hst : s ≤ t) (ht : t ≤ m) : a (i + s) ∣ a (i + t) := by
    induction t, hst using Nat.le_induction with
    | base => exact dvd_refl _
    | succ t hst ih =>
      rw [hstep ⟨t, by omega⟩]
      exact (ih (by omega)).trans (dvd_mul_right _ _)
  refine ⟨m, hm, hs, Finset.univ.image p, ?_, ?_⟩
  · simpa [Finset.card_image_of_injective _ hd] using hM
  · intro q hq
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hq
    refine ⟨hp r, ?_, hnew r⟩
    have hh : p r ∣ a (i + (r.val + 1)) := by
      rw [hstep r]
      exact dvd_mul_left _ _
    exact hh.trans (hdiv (show r.val + 1 ≤ m by omega) (le_rfl (a := m)))

theorem ca_candidate_forces_jump {a c : ℕ → ℕ} {k M i j : ℕ} {α : ℝ}
    (hk : 1 ≤ k) (hα : 0 < α) (hα' : α < 1) (ha : CATailEnumeration a)
    (hc : CAContactIndices k α a c) (hl : c j ≤ i) (hr : i < c (j + 1))
    (h : RisingPrimeCandidate k α a M i) :
    M ≤ omega (a (c (j + 1)) / a (c j)) := by
  obtain ⟨m, _, hs, S, hM, hS⟩ := h
  have hright : i + m ≤ c (j + 1) := by
    by_contra hh
    exact rising_block_excludes_contacts (caX_strictMono ha hα) hs _ hr (by omega)
      (ca_adjacentContacts ha hc j).2.2.1
  have hu := contact_unique_of_reference hk hα hα' reference_CA
    ((hc.complete (c j)).mpr ⟨j, rfl⟩)
  have hv := contact_unique_of_reference hk hα hα' reference_CA
    ((hc.complete (c (j + 1))).mpr ⟨j + 1, rfl⟩)
  have hd₁ : a (c j) ∣ a i :=
    unique_left_ca_divisibility hu (tail_state_allowed ha i).1 (ha.strictMono.monotone hl)
  have hd₂ : a (i + m) ∣ a (c (j + 1)) :=
    unique_right_ca_divisibility (tail_state_allowed ha _).1 hv (ha.strictMono.monotone hright)
  have hd : a (c j) ∣ a (c (j + 1)) :=
    unique_ca_divisibility hu hv (ha.strictMono.monotone (hc.strictMono.monotone (Nat.le_succ j)))
  have hpositive := (tail_state_allowed ha (c (j + 1))).2
  have hq : a (c (j + 1)) / a (c j) ≠ 0 := by
    intro hh
    have he := exact_quotient_identity hd
    rw [hh, mul_zero] at he
    omega
  exact hM.trans (prime_set_card_le_omega hq S (fun p hp => by
    obtain ⟨hprime, hlast, hfresh⟩ := hS p hp
    exact ⟨hprime, fresh_prime_dvd_exact_quotient hd hprime (hlast.trans hd₂)
      (fun hpd => hfresh (hpd.trans hd₁))⟩))

/-- Positive lower frequency among genuine contact-to-contact jumps. -/
theorem ca_positive_large_jump_of_deficits {a c : ℕ → ℕ} {g : ℕ → ℝ}
    {k M : ℕ} {α β η : ℝ} (hk : 1 ≤ k) (hα : 0 < α) (hα' : α < 1)
    (ha : CATailEnumeration a) (hc : CAContactIndices k α a c)
    (hg : ∀ i, 0 ≤ g i) (hη : 0 ≤ η) (hβη : β < η)
    (hrev : LongReversalsCrowded (caSlope k α a) g β) (hdef : WindowDeficitsSmall g η)
    (hblocks : PositiveLowerFrequency (RisingPrimeCandidate k α a M)) :
    PositiveLowerFrequency (fun j => M ≤ omega (a (c (j + 1)) / a (c j))) :=
  positive_jump_frequency_of_tight hc.strictMono
    (ca_edgeMassTight_of_windowDeficits hα ha hc hg hη hβη hrev hdef) hblocks
    (fun _ _ => ca_candidate_forces_jump hk hα hα' ha hc)


/-- A clean one-step prime move whose geometric slope is nonnegative. -/
def PrimeEdge (k : ℕ) (α : ℝ) (a : ℕ → ℕ) (i : ℕ) : Prop :=
  0 ≤ caSlope k α a i ∧ ∃ p : ℕ, Nat.Prime p ∧ ¬p ∣ a i ∧ a (i + 1) = a i * p

theorem supported_prime_edge_forces_jump {a c : ℕ → ℕ} {k i j : ℕ} {α : ℝ}
    (hα : 0 < α) (ha : CATailEnumeration a) (hc : CAContactIndices k α a c)
    (hl : c j ≤ i) (hr : i < c (j + 1))
    (hp : PrimeEdge k α a i ∧ Supports (caX α a) (caY k a) i (caSlope k α a i)) :
    i = c j ∧ faceLength c j = 1 ∧ Nat.Prime (a (c (j + 1)) / a (c j)) := by
  have hends := supports_both_endpoints (caX_strictMono ha hα) (Nat.lt_succ_self i) hp.2
  have he₁ : i = c j := by
    by_contra h
    exact (ca_adjacentContacts ha hc j).2.2.2 i (by omega) hr hends.1
  have he₂ : i + 1 = c (j + 1) := by
    by_contra h
    exact (ca_adjacentContacts ha hc j).2.2.2 (i + 1) (by omega) (by omega) hends.2
  obtain ⟨p, hprime, _, hstep⟩ := hp.1.2
  refine ⟨he₁, ?_, ?_⟩
  · unfold faceLength
    omega
  rw [← he₂, ← he₁, hstep, Nat.mul_div_cancel_left _ (show 0 < a i by
    have := (tail_state_allowed ha i).2
    omega)]
  exact hprime

theorem ca_positive_prime_zero_skip_of_shielding {a c : ℕ → ℕ} {k : ℕ} {α : ℝ}
    (hα : 0 < α) (ha : CATailEnumeration a) (hc : CAContactIndices k α a c)
    (hl : UniformlyLocallyOrdered (caSlope k α a) (PrimeEdge k α a))
    (hr : RemoteObstructionsSmall (caSlope k α a)) :
    PositiveLowerFrequency (fun j => faceLength c j = 1 ∧ Nat.Prime (a (c (j + 1)) / a (c j))) :=
  positive_single_edge_jump hc.strictMono
    (positive_supporting_edges (caX_strictMono ha hα) (fun _ h => h.1) hl hr)
    (fun _ _ => supported_prime_edge_forces_jump hα ha hc)

end
end CAFrequency
