module

public import BorelRenewal.Faces

open Set MeasureTheory Function
open scoped ENNReal BigOperators

@[expose] public section

namespace BorelRenewal

noncomputable def contactIntensity (δ : ℝ) : ℝ≥0∞ :=
  bilateralExp (globalContactEvent δ 0)

noncomputable def palmMeasure (δ : ℝ) (x : ℤ) : Measure ExpSample :=
  (bilateralExp (globalContactEvent δ x))⁻¹ • bilateralExp.restrict (globalContactEvent δ x)

theorem palmMeasure_isProbability {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) (x : ℤ) :
    IsProbabilityMeasure (palmMeasure δ x) := by
  constructor
  rw [palmMeasure, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel (ne_of_gt (contact_probability_pos hδ hδ' x)) (measure_ne_top _ _)]

def faceWordEvent (δ : ℝ) (c : ℕ → ℤ) (k : ℕ) : Set ExpSample :=
  {E | FaceWord (bilateralPath δ E) c k}

theorem faceWord_probability {k : ℕ} (n : Fin k → ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    {c : ℕ → ℤ} (hc : StrictMono c)
    (hlen : ∀ i : Fin k, c (i.val + 1) = c i.val + (n i : ℤ) + 1) (x : ℤ) :
    bilateralExp (faceWordEvent δ c k) =
      bilateralExp (globalContactEvent δ x) * ∏ i, borelMass δ (n i) := by
  have he : faceWordEvent δ c k =ᵐ[bilateralExp] globalHullWord δ c k := by
    filter_upwards [bilateralPath_ae_coercive hδ', bilateralPath_ae_noCollinear δ] with E hE hnt
    exact propext ((hullWord_iff_faceWord hE hnt hc k).symm)
  rw [measure_congr he, global_word_probability n hδ hc hlen x]

/-- Joint Palm cylinder probabilities. The cut at x can be anywhere in the word.
This includes words entirely on either side and words spanning x. -/
theorem borel_palm_renewal {k : ℕ} (n : Fin k → ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    {c : ℕ → ℤ} (hc : StrictMono c)
    (hlen : ∀ i : Fin k, c (i.val + 1) = c i.val + (n i : ℤ) + 1)
    (r : ℕ) (hr : r ≤ k) :
    palmMeasure δ (c r) (faceWordEvent δ c k) = ∏ i, borelMass δ (n i) := by
  have hs : faceWordEvent δ c k ⊆ globalContactEvent δ (c r) := by
    intro E hE
    change FaceWord (bilateralPath δ E) c k at hE
    cases r with
    | zero => exact hE.1
    | succ r => exact (hE.2 r (by omega)).2.2.1
  have hm : MeasurableSet (faceWordEvent δ c k) := measurableSet_faceWordEvent δ c k
  have hp := faceWord_probability n hδ hδ' hc hlen (c r)
  rw [palmMeasure, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply hm, Set.inter_eq_left.mpr hs,
    hp, ← mul_assoc, ENNReal.inv_mul_cancel
      (ne_of_gt (contact_probability_pos hδ hδ' (c r))) (measure_ne_top _ _), one_mul]

def gapEvent (δ : ℝ) (x : ℤ) (n : ℕ) : Set ExpSample :=
  {E | NextContact (bilateralPath δ E) x (x + (n : ℤ) + 1)}

theorem measurableSet_gapEvent (δ : ℝ) (x : ℤ) (n : ℕ) :
    MeasurableSet (gapEvent δ x n) :=
  measurableSet_nextContactEvent δ x _

private theorem gapEvent_eq_word (δ : ℝ) (x : ℤ) (n : ℕ) :
    gapEvent δ x n = faceWordEvent δ (fun i => x + (i : ℤ) * ((n : ℤ) + 1)) 1 := by
  ext E
  constructor
  · intro h
    change NextContact _ _ _ at h
    refine ⟨by simpa using h.2.1, fun i hi => ?_⟩
    have : i = 0 := by omega
    subst i
    simpa [add_assoc] using h
  · rintro ⟨_, h⟩
    change NextContact (bilateralPath δ E) x (x + (n : ℤ) + 1)
    simpa [add_assoc] using h 0 Nat.zero_lt_one

private theorem gapCut_mono (x : ℤ) (n : ℕ) :
    StrictMono (fun i : ℕ => x + (i : ℤ) * ((n : ℤ) + 1)) := by
  intro i j hij
  have hij' : (i : ℤ) < (j : ℤ) := by exact_mod_cast hij
  exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_right hij' (show (0 : ℤ) < (n : ℤ) + 1 by omega))

theorem gap_probability {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) (x : ℤ) (n : ℕ) :
    bilateralExp (gapEvent δ x n) = contactIntensity δ * borelMass δ n := by
  rw [gapEvent_eq_word, contactIntensity]
  have hlen (i : Fin 1) :
      x + ((i.val + 1 : ℕ) : ℤ) * ((n : ℤ) + 1) =
        x + (i.val : ℤ) * ((n : ℤ) + 1) + (n : ℤ) + 1 := by
    simp [add_assoc]
  simpa using faceWord_probability (fun _ : Fin 1 => n) hδ hδ' (gapCut_mono x n) hlen 0

theorem palm_gap_probability {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) (x : ℤ) (n : ℕ) :
    palmMeasure δ x (gapEvent δ x n) = borelMass δ n := by
  rw [gapEvent_eq_word]
  have hlen (i : Fin 1) :
      x + ((i.val + 1 : ℕ) : ℤ) * ((n : ℤ) + 1) =
        x + (i.val : ℤ) * ((n : ℤ) + 1) + (n : ℤ) + 1 := by
    simp [add_assoc]
  simpa using borel_palm_renewal (fun _ : Fin 1 => n) hδ hδ' (gapCut_mono x n) hlen 0 (by omega)

theorem borelMass_normalized {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) :
    ∑' n, borelMass δ n = 1 := by
  have hd : Pairwise (Disjoint on gapEvent δ 0) := by
    intro i j hij
    change Disjoint (gapEvent δ 0 i) (gapEvent δ 0 j)
    rw [Set.disjoint_left]
    intro E hi hj
    have he := nextContact_unique_right (z := bilateralPath δ E) hi hj
    apply hij
    omega
  have hs : (⋃ n, gapEvent δ 0 n) =ᵐ[bilateralExp] globalContactEvent δ 0 := by
    filter_upwards [bilateralPath_ae_coercive hδ', bilateralPath_ae_noCollinear δ] with E hE hnt
    apply propext
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩
      exact hn.2.1
    · intro hx
      obtain ⟨y, hy, _⟩ := next_contact_with_chord hE hnt hx
      let n := (y - 1).toNat
      have hy' : y = (0 : ℤ) + (n : ℤ) + 1 := by have := hy.1; dsimp [n]; omega
      refine ⟨n, ?_⟩
      change NextContact (bilateralPath δ E) 0 (0 + (n : ℤ) + 1)
      rw [← hy']
      exact hy
  have h := measure_iUnion hd (measurableSet_gapEvent δ 0) (μ := bilateralExp)
  rw [measure_congr hs] at h
  simp_rw [gap_probability hδ hδ'] at h
  rw [ENNReal.tsum_mul_left] at h
  have h0 : contactIntensity δ ≠ 0 := ne_of_gt (contact_probability_pos hδ hδ' 0)
  have ht : contactIntensity δ ≠ ∞ := measure_ne_top _ _
  have h' := congrArg (fun v : ℝ≥0∞ => (contactIntensity δ)⁻¹ * v) h
  change (contactIntensity δ)⁻¹ * contactIntensity δ =
    (contactIntensity δ)⁻¹ * (contactIntensity δ * ∑' n, borelMass δ n) at h'
  rw [← mul_assoc, ENNReal.inv_mul_cancel h0 ht, one_mul] at h'
  exact h'.symm

end BorelRenewal
