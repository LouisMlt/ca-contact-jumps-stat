module

public import CAFrequency.Deficit
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter
open scoped BigOperators

namespace CAFrequency

noncomputable section

def faceLength (c : ℕ → ℕ) (j : ℕ) : ℕ := c (j + 1) - c j

/-- Completed faces in the prefix ending at contact c(J). -/
def longFaceMass (c : ℕ → ℕ) (K J : ℕ) : ℝ :=
  ∑ j ∈ Finset.range J, if K < faceLength c j then (faceLength c j : ℝ) else 0

def EdgeMassTight (c : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ᶠ J : ℕ in atTop, longFaceMass c K J ≤ ε * c J

def WindowDeficitsSmall (g : ℕ → ℝ) (η : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ ell : ℕ, 0 < ell ∧
    ∀ᶠ N : ℕ in atTop, intervalMass (deficit g η ell) 0 N ≤ ε * N

/-- Only late reversal intervals of sufficiently great length are constrained.
The premise has no endpoint-localization requirement. -/
def LongReversalsCrowded (s g : ℕ → ℝ) (β : ℝ) : Prop :=
  ∃ R : ℕ, ∀ᶠ u : ℕ in atTop, ∀ v : ℕ, u + R ≤ v → u < v → s u ≤ s v →
    intervalMass g u v ≤ β * (v - u : ℕ)

theorem faceMass_sum {c : ℕ → ℕ} (hc : StrictMono c) (g : ℕ → ℝ) (J : ℕ) :
    (∑ j ∈ Finset.range J, intervalMass g (c j) (c (j + 1))) =
      intervalMass g (c 0) (c J) := by
  induction J with
  | zero => simp [intervalMass]
  | succ j ih =>
    rw [Finset.sum_range_succ, ih, intervalMass_split _ (hc.monotone (Nat.zero_le _))
      (hc.monotone (Nat.le_succ _))]

theorem faceLength_sum {c : ℕ → ℕ} (hc : StrictMono c) (J : ℕ) :
    (∑ j ∈ Finset.range J, (faceLength c j : ℝ)) = (c J : ℝ) - c 0 := by
  have hh := faceMass_sum hc (fun _ => 1) J
  simp only [intervalMass, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one] at hh
  rw [Nat.cast_sub (hc.monotone (Nat.zero_le _))] at hh
  exact hh

private theorem eventually_at_contact_prefix {c : ℕ → ℕ} (hc : StrictMono c)
    {p : ℕ → Prop} (hp : ∀ᶠ N in atTop, p N) : ∀ᶠ J in atTop, p (c J) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hp
  exact eventually_atTop.2 ⟨N, fun J hJ => hN _ (hJ.trans hc.le_apply)⟩

/-- Only the interior of sufficiently long completed faces must have
a low gap average. -/
def LongFacesCrowded (c : ℕ → ℕ) (g : ℕ → ℝ) (β : ℝ) : Prop :=
  ∃ R : ℕ, ∀ᶠ j : ℕ in atTop, R ≤ faceLength c j →
    intervalMass g (c j) (c (j + 1) - 1) ≤ β * (c (j + 1) - 1 - c j : ℕ)

/-- Charge each completed long face to its own gap-deficit interval. -/
theorem edgeMassTight_of_crowdedFaces {g : ℕ → ℝ} {c : ℕ → ℕ}
    (hc : StrictMono c) (hg : ∀ i, 0 ≤ g i) {β η : ℝ} (hη : 0 ≤ η) (hβη : β < η)
    (hfaces : LongFacesCrowded c g β) (hdef : WindowDeficitsSmall g η) : EdgeMassTight c := by
  intro ε hε
  let a := (η - β) / 4
  have ha : 0 < a := by dsimp [a]; linarith
  obtain ⟨ell, he, hdef'⟩ := hdef (a * ε) (mul_pos ha hε)
  obtain ⟨R, hR⟩ := hfaces
  obtain ⟨U, hU⟩ := eventually_atTop.1 hR
  obtain ⟨B, hB⟩ := exists_nat_gt (2 * η * (ell : ℝ) / (η - β))
  let K := max (B + ell + R + 2) ((Finset.range U).sup fun j => faceLength c j)
  have hK : B + ell + R + 2 ≤ K := le_max_left _ _
  have hcharge (j : ℕ) :
      a * (if K < faceLength c j then (faceLength c j : ℝ) else 0) ≤
        intervalMass (deficit g η ell) (c j) (c (j + 1)) := by
    by_cases hj : K < faceLength c j
    · have hUj : U ≤ j := by
        by_contra hh
        have hi : j ∈ Finset.range U := Finset.mem_range.mpr (by omega)
        have hle := (Finset.le_sup (f := faceLength c) hi).trans
          (le_max_right (B + ell + R + 2) ((Finset.range U).sup (faceLength c)))
        exact (not_lt_of_ge (show faceLength c j ≤ K from hle)) hj
      let u := c j
      let v := c (j + 1) - 1
      have hlen : v - u + 1 = faceLength c j := by
        have hp : c j < c (j + 1) := hc (Nat.lt_succ_self j)
        unfold faceLength
        dsimp [u, v]
        omega
      have he' : ell ≤ v - u := by omega
      have hβ0 : 0 < η - β := sub_pos.mpr hβη
      have hscale : 2 * η * (ell : ℝ) ≤ (η - β) * (v - u : ℕ) := by
        have hh : (2 * η * (ell : ℝ)) / (η - β) ≤ ((v - u : ℕ) : ℝ) :=
          hB.le.trans (by exact_mod_cast (show B ≤ v - u by omega))
        simpa only [mul_comm] using (div_le_iff₀ hβ0).mp hh
      have hm := hU j hUj (by omega)
      have hb := crowded_interval_charge hg he he' hscale hm hη
      have hcast : (faceLength c j : ℝ) ≤ 2 * ((v - u : ℕ) : ℝ) := by
        exact_mod_cast (show faceLength c j ≤ 2 * (v - u) by omega)
      rw [ite_eq_left hj]
      calc
        a * (faceLength c j : ℝ) ≤ a * (2 * ((v - u : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hcast ha.le
        _ = (η - β) / 2 * (v - u : ℕ) := by dsimp [a]; ring
        _ ≤ _ := hb.trans (intervalMass_mono_interval (fun _ => deficit_nonneg _ _ _ _)
          le_rfl (Nat.sub_le _ _))
    · rw [ite_eq_right hj, mul_zero]
      exact intervalMass_nonneg (fun _ => deficit_nonneg _ _ _ _) _ _
  refine ⟨K, ?_⟩
  filter_upwards [eventually_at_contact_prefix hc hdef'] with J hJ
  have hsum : a * longFaceMass c K J ≤ a * (ε * (c J : ℝ)) := by
    unfold longFaceMass
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ j ∈ Finset.range J, intervalMass (deficit g η ell) (c j) (c (j + 1)) :=
        Finset.sum_le_sum (fun j _ => hcharge j)
      _ = intervalMass (deficit g η ell) (c 0) (c J) := faceMass_sum hc _ _
      _ ≤ intervalMass (deficit g η ell) 0 (c J) :=
        intervalMass_mono_interval (fun _ => deficit_nonneg _ _ _ _) (Nat.zero_le _) le_rfl
      _ ≤ a * (ε * (c J : ℝ)) := by simpa only [mul_assoc] using hJ
  exact le_of_mul_le_mul_left hsum ha


theorem longFacesCrowded_of_reversals {x y g : ℕ → ℝ} {c : ℕ → ℕ} {β : ℝ}
    (hx : StrictMono x) (hc : StrictMono c) (hface : ∀ j, AdjacentContacts x y (c j) (c (j + 1)))
    (hrev : LongReversalsCrowded (edgeSlope x y) g β) : LongFacesCrowded c g β := by
  obtain ⟨R, hR⟩ := hrev
  refine ⟨R + 2, ?_⟩
  filter_upwards [eventually_at_contact_prefix hc hR] with j hj hlen
  have hp := hc (Nat.lt_succ_self j)
  unfold faceLength at hlen
  have hsl := adjacent_face_endpoint_reversal hx (hface j)
  exact hj _ (by omega) (by omega) (hsl.1.trans hsl.2)

/-- The adjacent-contact geometry supplies exactly the endpoint reversal required. -/
theorem edgeMassTight_of_windowDeficits {x y g : ℕ → ℝ} {c : ℕ → ℕ}
    (hx : StrictMono x) (hc : StrictMono c) (hface : ∀ j, AdjacentContacts x y (c j) (c (j + 1)))
    (hg : ∀ i, 0 ≤ g i) {β η : ℝ} (hη : 0 ≤ η) (hβη : β < η)
    (hrev : LongReversalsCrowded (edgeSlope x y) g β)
    (hdef : WindowDeficitsSmall g η) : EdgeMassTight c :=
  edgeMassTight_of_crowdedFaces hc hg hη hβη (longFacesCrowded_of_reversals hx hc hface hrev) hdef

/-- Count in a fixed integer prefix. Indices start at zero. -/
def prefixCount (p : ℕ → Prop) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range N).filter p).card

def PositiveLowerFrequency (p : ℕ → Prop) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ᶠ N : ℕ in atTop, d * N ≤ (prefixCount p N : ℝ)

theorem prefixCount_mono {p q : ℕ → Prop} (h : ∀ i, p i → q i) (N : ℕ) :
    prefixCount p N ≤ prefixCount q N := by
  classical
  unfold prefixCount
  apply Finset.card_le_card
  intro i hi
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, h i hi.2⟩

theorem positiveFrequency_mono {p q : ℕ → Prop} (h : ∀ i, p i → q i)
    (hp : PositiveLowerFrequency p) : PositiveLowerFrequency q := by
  obtain ⟨d, hd, hp⟩ := hp
  refine ⟨d, hd, ?_⟩
  filter_upwards [hp] with N hN
  exact hN.trans (by exact_mod_cast prefixCount_mono h N)

private theorem faceCount_of_tight {c : ℕ → ℕ} (hc : StrictMono c) (ht : EdgeMassTight c) :
    ∃ K : ℕ, 0 < K ∧ ∀ᶠ J : ℕ in atTop, (c J : ℝ) / 2 ≤ (K : ℝ) * J := by
  obtain ⟨K, hK⟩ := ht (1/4) (by norm_num)
  refine ⟨K + 1, by omega, ?_⟩
  have hc0 : ∀ᶠ J : ℕ in atTop, (c 0 : ℝ) ≤ (c J : ℝ)/4 := by
    refine eventually_atTop.2 ⟨4 * c 0, fun n hn => ?_⟩
    have hh : (4 * c 0 : ℕ) ≤ c n := hn.trans hc.le_apply
    have hh' : (4 : ℝ) * (c 0 : ℝ) ≤ (c n : ℝ) := by exact_mod_cast hh
    linarith only [hh']
  filter_upwards [hK, hc0] with J hJ h0
  have hsum : (∑ j ∈ Finset.range J, (faceLength c j : ℝ)) ≤
      longFaceMass c K J + ((K + 1 : ℕ) : ℝ) * J := by
    unfold longFaceMass
    rw [← show (∑ _ ∈ Finset.range J, ((K + 1 : ℕ) : ℝ)) =
      ((K + 1 : ℕ) : ℝ) * (J : ℝ) by simp [nsmul_eq_mul]; ring, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    split_ifs with hh
    · exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    · simp only [zero_add]
      exact_mod_cast (show faceLength c j ≤ K + 1 by omega)
  rw [faceLength_sum hc] at hsum
  linarith only [hsum, hJ, h0]

/-- Pass from contact-ending prefixes to arbitrary prefixes by using the first
contact at or after the truncation. No terminal-face hypothesis is needed. -/
theorem positive_contact_density_of_tight {c : ℕ → ℕ} (hc : StrictMono c)
    (ht : EdgeMassTight c) : PositiveLowerFrequency (fun i => ∃ j, c j = i) := by
  classical
  obtain ⟨K, hK, hfreq⟩ := faceCount_of_tight hc ht
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.1 hfreq
  have hKr : 0 < (K : ℝ) := by exact_mod_cast hK
  refine ⟨1 / (2 * (K : ℝ)), by positivity, eventually_atTop.2 ⟨c J₀ + 1, fun N hN => ?_⟩⟩
  have hex : ∃ j, N ≤ c j := ⟨N, hc.le_apply⟩
  let J := Nat.find hex
  have hNJ : N ≤ c J := Nat.find_spec hex
  have hlarge : J₀ ≤ J := by
    by_contra hh
    have hm := hc.monotone (show J ≤ J₀ by omega)
    omega
  have hcard : prefixCount (fun i => ∃ j, c j = i) N = J := by
    unfold prefixCount
    have hset : ((Finset.range N).filter (fun i => ∃ j, c j = i)) =
        (Finset.range J).image c := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hi, j, rfl⟩
        have hj : j < J := by
          by_contra h
          have hh := hc.monotone (show J ≤ j by omega)
          omega
        exact ⟨j, hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨lt_of_not_ge (Nat.find_min hex hj), j, rfl⟩
    rw [hset, Finset.card_image_of_injective _ hc.injective, Finset.card_range]
  rw [hcard]
  have hNR : (N : ℝ) ≤ c J := by exact_mod_cast hNJ
  rw [← mul_div_right_comm, one_mul, div_le_iff₀ (by positivity)]
  linarith only [hJ₀ J hlarge, hNR, show (J : ℝ) * (2 * (K : ℝ)) =
    2 * ((K : ℝ) * (J : ℝ)) by ring]

end
end CAFrequency
