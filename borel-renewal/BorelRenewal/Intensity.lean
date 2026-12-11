module

public import BorelRenewal.BorelMean

open Set MeasureTheory Function
open scoped BigOperators ENNReal

@[expose] public section

namespace BorelRenewal

abbrev OriginGap := Σ n : ℕ, Fin (n + 1)

/-- The origin lies in the gap beginning r steps before it, with the
right endpoint excluded. The label stores the length minus one and r. -/
def coveringGap (δ : ℝ) (i : OriginGap) : Set ExpSample :=
  gapEvent δ (-(i.2.val : ℤ)) i.1

private theorem coveringGap_disjoint (δ : ℝ) : Pairwise (Disjoint on coveringGap δ) := by
  intro i j hij
  change Disjoint (coveringGap δ i) (coveringGap δ j)
  rw [Set.disjoint_left]
  intro E hE hE'
  rcases i with ⟨n, r⟩
  rcases j with ⟨m, s⟩
  change NextContact _ (-(r.val : ℤ)) (-(r.val : ℤ) + (n : ℤ) + 1) at hE
  change NextContact _ (-(s.val : ℤ)) (-(s.val : ℤ) + (m : ℤ) + 1) at hE'
  have hr : 0 < -(r.val : ℤ) + (n : ℤ) + 1 := by omega
  have hs : 0 < -(s.val : ℤ) + (m : ℤ) + 1 := by omega
  have he : r.val = s.val := by
    rcases lt_trichotomy r.val s.val with h | h | h
    · exact (hE'.2.2.2 _ (by omega) (by omega) hE.2.1).elim
    · exact h
    · exact (hE.2.2.2 _ (by omega) (by omega) hE'.2.1).elim
  have hstart : -(r.val : ℤ) = -(s.val : ℤ) := by omega
  rw [← hstart] at hE'
  have hh := nextContact_unique_right hE hE'
  have hnm : n = m := by omega
  subst m
  have hrs : r = s := Fin.ext he
  subst s
  exact hij rfl

private theorem exists_coveringGap {δ : ℝ} {E : ExpSample}
    (hC : CoercivePath (bilateralPath δ E)) (hT : NoCollinearTriples (bilateralPath δ E)) :
    ∃ i : OriginGap, E ∈ coveringGap δ i := by
  classical
  let z := bilateralPath δ E
  obtain ⟨x, hx, hxc⟩ := (contacts_unbounded hC hT 0).1
  have hex : ∃ r : ℕ, SupportContact z univ (-(r : ℤ)) := by
    refine ⟨(-x).toNat, ?_⟩
    have he : -(((-x).toNat : ℕ) : ℤ) = x := by omega
    simpa only [he] using hxc
  let r := Nat.find hex
  have hrc : SupportContact z univ (-(r : ℤ)) := Nat.find_spec hex
  obtain ⟨y, hy, _⟩ := next_contact_with_chord hC hT hrc
  have hypos : 0 < y := by
    by_contra h
    let s := (-y).toNat
    have he : -(s : ℤ) = y := by dsimp [s]; omega
    have hlt : s < r := by
      have := hy.1
      omega
    exact (Nat.find_min hex hlt) (by rw [he]; exact hy.2.2.1)
  let n := (y + (r : ℤ) - 1).toNat
  have hr : r < n + 1 := by dsimp [n]; omega
  refine ⟨⟨n, ⟨r, hr⟩⟩, ?_⟩
  change NextContact z (-(r : ℤ)) (-(r : ℤ) + (n : ℤ) + 1)
  have he : -(r : ℤ) + (n : ℤ) + 1 = y := by dsimp [n]; omega
  rw [he]
  exact hy

/-- Counting the disjoint gaps covering the origin gives the reciprocal-mean law. -/
theorem contactIntensity_mul_mean {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) :
    contactIntensity δ * (∑' n, (n + 1 : ℕ) * borelMass δ n) = 1 := by
  have hm (i : OriginGap) : MeasurableSet (coveringGap δ i) := measurableSet_gapEvent δ _ _
  have hae : ∀ᵐ E ∂bilateralExp, E ∈ ⋃ i : OriginGap, coveringGap δ i := by
    filter_upwards [bilateralPath_ae_coercive hδ', bilateralPath_ae_noCollinear δ] with E hC hT
    exact mem_iUnion.mpr (exists_coveringGap hC hT)
  have hone : bilateralExp (⋃ i : OriginGap, coveringGap δ i) = 1 := by
    rw [← measure_univ (μ := bilateralExp)]
    exact (ae_iff_measure_eq (p := fun E => E ∈ ⋃ i : OriginGap, coveringGap δ i)
      (MeasurableSet.iUnion hm).nullMeasurableSet).1 hae
  rw [measure_iUnion (coveringGap_disjoint δ) hm] at hone
  have hprob (i : OriginGap) : bilateralExp (coveringGap δ i) =
      contactIntensity δ * borelMass δ i.1 := gap_probability hδ hδ' _ _
  simp_rw [hprob] at hone
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_sigma'] at hone
  simpa only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    using hone

theorem contactIntensity_eq {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    contactIntensity δ = ENNReal.ofReal (1 - δ) := by
  have h := contactIntensity_mul_mean hδ.le hδ'
  have hp : 0 < 1 - δ := sub_pos.mpr hδ'
  rw [borelMass_mean hδ hδ', one_div, ENNReal.ofReal_inv_of_pos hp] at h
  have hn : ENNReal.ofReal (1 - δ) ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have h' := congrArg (fun r : ℝ≥0∞ => r * ENNReal.ofReal (1 - δ)) h
  change contactIntensity δ * (ENNReal.ofReal (1 - δ))⁻¹ * ENNReal.ofReal (1 - δ) =
    1 * ENNReal.ofReal (1 - δ) at h'
  rw [mul_assoc, ENNReal.inv_mul_cancel hn ENNReal.ofReal_ne_top, mul_one, one_mul] at h'
  exact h'

theorem contact_probability_eq {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (x : ℤ) :
    bilateralExp (globalContactEvent δ x) = ENNReal.ofReal (1 - δ) :=
  (contact_probability_stationary hδ.le x 0).trans (contactIntensity_eq hδ hδ')

theorem borelMass_zero_skip (δ : ℝ) :
    borelMass δ 0 = ENNReal.ofReal (Real.exp (-δ)) := by
  simp [borelMass]

theorem zero_skip_palm_probability {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) (x : ℤ) :
    palmMeasure δ x (gapEvent δ x 0) = ENNReal.ofReal (Real.exp (-δ)) :=
  (palm_gap_probability hδ hδ' x 0).trans (borelMass_zero_skip δ)

end BorelRenewal
