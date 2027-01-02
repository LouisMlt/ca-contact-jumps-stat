module

public import BorelRenewal.Intensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.FunProp

open Set MeasureTheory Filter
open scoped ENNReal BigOperators

@[expose] public section

namespace BorelRenewal

noncomputable def nextVertex (z : ℤ → ℝ) (a : ℤ) : ℤ := by
  classical
  exact if h : ∃ b, NextContact z a b then Classical.choose h else a + 1

noncomputable def prevVertex (z : ℤ → ℝ) (b : ℤ) : ℤ := by
  classical
  exact if h : ∃ a, NextContact z a b then Classical.choose h else b - 1

theorem nextVertex_spec {z : ℤ → ℝ} {a : ℤ} (h : ∃ b, NextContact z a b) :
    NextContact z a (nextVertex z a) := by
  rw [nextVertex, dite_eq_left h]
  exact Classical.choose_spec h

theorem prevVertex_spec {z : ℤ → ℝ} {b : ℤ} (h : ∃ a, NextContact z a b) :
    NextContact z (prevVertex z b) b := by
  rw [prevVertex, dite_eq_left h]
  exact Classical.choose_spec h

private theorem nextVertex_eq_iff {z : ℤ → ℝ} {a b : ℤ} :
    nextVertex z a = b ↔ NextContact z a b ∨ ((¬ ∃ t, NextContact z a t) ∧ b = a + 1) := by
  classical
  by_cases h : ∃ t, NextContact z a t
  · simp only [h, not_true_eq_false, false_and, or_false]
    exact ⟨fun he => he ▸ nextVertex_spec h, nextContact_unique_right (nextVertex_spec h)⟩
  · rw [nextVertex, dite_eq_right h]
    have hn : ¬ NextContact z a b := fun hb => h ⟨b, hb⟩
    simp [h, hn, eq_comm]

private theorem prevVertex_eq_iff {z : ℤ → ℝ} {a b : ℤ} :
    prevVertex z b = a ↔ NextContact z a b ∨ ((¬ ∃ t, NextContact z t b) ∧ a = b - 1) := by
  classical
  by_cases h : ∃ t, NextContact z t b
  · simp only [h, not_true_eq_false, false_and, or_false]
    exact ⟨fun he => he ▸ prevVertex_spec h, nextContact_unique_left (prevVertex_spec h)⟩
  · rw [prevVertex, dite_eq_right h]
    have hn : ¬ NextContact z a b := fun hb => h ⟨a, hb⟩
    simp [h, hn, eq_comm]

private theorem measurable_ex_next (δ : ℝ) (a : ℤ) :
    MeasurableSet {E | ∃ b, NextContact (bilateralPath δ E) a b} := by
  simp only [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun b => measurableSet_nextContactEvent δ a b

private theorem measurable_ex_prev (δ : ℝ) (b : ℤ) :
    MeasurableSet {E | ∃ a, NextContact (bilateralPath δ E) a b} := by
  simp only [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun a => measurableSet_nextContactEvent δ a b

theorem measurable_nextVertex (δ : ℝ) (a : ℤ) :
    Measurable (fun E => nextVertex (bilateralPath δ E) a) := by
  apply measurable_to_countable'
  intro b
  simp only [preimage, mem_singleton_iff, nextVertex_eq_iff, Set.ofPred_or, Set.ofPred_and]
  refine (measurableSet_nextContactEvent δ a b).union ((measurable_ex_next δ a).compl.inter ?_)
  by_cases h : b = a + 1 <;> simp [h]

theorem measurable_prevVertex (δ : ℝ) (b : ℤ) :
    Measurable (fun E => prevVertex (bilateralPath δ E) b) := by
  apply measurable_to_countable'
  intro a
  simp only [preimage, mem_singleton_iff, prevVertex_eq_iff, Set.ofPred_or, Set.ofPred_and]
  refine (measurableSet_nextContactEvent δ a b).union ((measurable_ex_prev δ b).compl.inter ?_)
  by_cases h : a = b - 1 <;> simp [h]

private theorem measurable_random_index {Ω β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] [MeasurableSingletonClass β] [Countable β] [MeasurableSpace γ]
    {f : β → Ω → γ} {a : Ω → β} (hf : ∀ i, Measurable (f i)) (ha : Measurable a) :
    Measurable fun w => f (a w) w := by
  intro s hs
  have he : (fun w => f (a w) w) ⁻¹' s =
      ⋃ i : β, a ⁻¹' {i} ∩ (f i) ⁻¹' s := by
    ext w
    simp
  rw [he]
  exact MeasurableSet.iUnion fun i =>
    (ha (measurableSet_singleton _)).inter (hf i hs)

noncomputable def forwardContact (z : ℤ → ℝ) (a : ℤ) : ℕ → ℤ :=
  Nat.rec a (fun _ ih => nextVertex z ih)

noncomputable def backwardContact (z : ℤ → ℝ) (a : ℤ) : ℕ → ℤ :=
  Nat.rec a (fun _ ih => prevVertex z ih)

theorem forwardContact_succ (z : ℤ → ℝ) (a : ℤ) (n : ℕ) :
    forwardContact z a (n + 1) = nextVertex z (forwardContact z a n) := rfl

theorem backwardContact_succ (z : ℤ → ℝ) (a : ℤ) (n : ℕ) :
    backwardContact z a (n + 1) = prevVertex z (backwardContact z a n) := rfl

/-- Contact indices increase from left to right, with the marked contact at index zero. -/
noncomputable def contactAt (z : ℤ → ℝ) (a : ℤ) (i : ℤ) : ℤ :=
  if 0 ≤ i then forwardContact z a i.toNat else backwardContact z a (-i).toNat

@[simp] theorem contactAt_zero (z : ℤ → ℝ) (a : ℤ) : contactAt z a 0 = a := by
  simp [contactAt, forwardContact]

theorem contactAt_nonpos (z : ℤ → ℝ) (a : ℤ) {i : ℤ} (hi : i ≤ 0) :
    contactAt z a i = backwardContact z a (-i).toNat := by
  rcases hi.lt_or_eq with h | rfl
  · simp [contactAt, not_le.mpr h]
  · simp [backwardContact]

theorem contactAt_next {z : ℤ → ℝ} {a : ℤ} (hz : CoercivePath z)
    (hnt : NoCollinearTriples z) (ha : SupportContact z univ a) (i : ℤ) :
    NextContact z (contactAt z a i) (contactAt z a (i + 1)) := by
  have hf (n : ℕ) : NextContact z (forwardContact z a n) (forwardContact z a (n + 1)) := by
    induction n with
    | zero =>
      exact nextVertex_spec (Exists.imp (fun _ h => h.1) (next_contact_with_chord hz hnt ha))
    | succ n ih =>
      exact nextVertex_spec (Exists.imp (fun _ h => h.1) (next_contact_with_chord hz hnt ih.2.2.1))
  have hb (n : ℕ) : NextContact z (backwardContact z a (n + 1)) (backwardContact z a n) := by
    induction n with
    | zero => exact prevVertex_spec (prev_contact_exists hz hnt ha)
    | succ n ih => exact prevVertex_spec (prev_contact_exists hz hnt ih.2.1)
  by_cases hi : 0 ≤ i
  · have hn : (i + 1).toNat = i.toNat + 1 := by omega
    simp only [contactAt, hi, ite_true, show 0 ≤ i + 1 by omega, hn]
    exact hf _
  · rw [contactAt_nonpos z a (by omega), contactAt_nonpos z a (by omega)]
    have hn : (-i).toNat = (-(i + 1)).toNat + 1 := by omega
    rw [hn]
    exact hb _

@[fun_prop] theorem measurable_contactAt (δ : ℝ) (a i : ℤ) :
    Measurable (fun E => contactAt (bilateralPath δ E) a i) := by
  have hf (n : ℕ) : Measurable (fun E => forwardContact (bilateralPath δ E) a n) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih => exact measurable_random_index (measurable_nextVertex δ) ih
  have hb (n : ℕ) : Measurable (fun E => backwardContact (bilateralPath δ E) a n) := by
    induction n with
    | zero => exact measurable_const
    | succ n ih => exact measurable_random_index (measurable_prevVertex δ) ih
  unfold contactAt
  split_ifs
  · exact hf _
  · exact hb _

/-- Number of lattice vertices skipped by the face at index i. -/
noncomputable def skippedAt (δ : ℝ) (a : ℤ) (E : ExpSample) (i : ℤ) : ℕ :=
  (contactAt (bilateralPath δ E) a (i + 1) - contactAt (bilateralPath δ E) a i - 1).toNat

@[fun_prop] theorem measurable_skippedAt (δ : ℝ) (a i : ℤ) :
    Measurable (fun E => skippedAt δ a E i) := by
  unfold skippedAt
  exact (measurable_of_countable (f := Int.toNat)).comp
    (((measurable_contactAt δ a (i + 1)).fun_sub (measurable_contactAt δ a i)).sub_const 1)

theorem palmMeasure_ac (δ : ℝ) (a : ℤ) : palmMeasure δ a ≪ bilateralExp :=
  Measure.smul_absolutelyContinuous.trans Measure.absolutelyContinuous_restrict

theorem palmMeasure_ae_contact (δ : ℝ) (a : ℤ) :
    ∀ᵐ E ∂palmMeasure δ a, E ∈ globalContactEvent δ a := by
  unfold palmMeasure
  exact (ae_restrict_mem (measurableSet_globalContactEvent δ a)).filter_mono
    Measure.smul_absolutelyContinuous.ae_le

theorem palmMeasure_ae_consecutive {δ : ℝ} (hδ' : δ < 1) (a : ℤ) :
    ∀ᵐ E ∂palmMeasure δ a, ∀ i, NextContact (bilateralPath δ E)
      (contactAt (bilateralPath δ E) a i) (contactAt (bilateralPath δ E) a (i + 1)) := by
  have hA := (palmMeasure_ac δ a).ae_le
  filter_upwards [(bilateralPath_ae_coercive hδ').filter_mono hA,
    (bilateralPath_ae_noCollinear δ).filter_mono hA, palmMeasure_ae_contact δ a] with E hc hn ha
  exact contactAt_next hc hn ha

def cumulative {k : ℕ} (n : Fin k → ℕ) : ℕ → ℤ
  | 0 => 0
  | i + 1 => cumulative n i + (if h : i < k then (n ⟨i, h⟩ : ℤ) else 0) + 1

def wordCut {k : ℕ} (n : Fin k → ℕ) (a : ℤ) (r i : ℕ) : ℤ :=
  a + cumulative n i - cumulative n r

theorem wordCut_mark {k : ℕ} (n : Fin k → ℕ) (a : ℤ) (r : ℕ) :
    wordCut n a r r = a := by unfold wordCut; omega

theorem wordCut_mono {k : ℕ} (n : Fin k → ℕ) (a : ℤ) (r : ℕ) :
    StrictMono (wordCut n a r) := by
  apply strictMono_nat_of_lt_succ
  intro i
  unfold wordCut
  rw [cumulative]
  split_ifs <;> omega

theorem wordCut_step {k : ℕ} (n : Fin k → ℕ) (a : ℤ) (r : ℕ) (i : Fin k) :
    wordCut n a r (i.val + 1) = wordCut n a r i.val + (n i : ℤ) + 1 := by
  unfold wordCut
  rw [cumulative, dite_eq_left i.isLt]
  have hi : (⟨i.val, i.isLt⟩ : Fin k) = i := Fin.ext rfl
  rw [hi]
  omega

private theorem eq_of_present_steps {f g : ℕ → ℤ} {k r : ℕ} (hr : r ≤ k)
    (ha : f r = g r) (hs : ∀ i < k, f (i + 1) - f i = g (i + 1) - g i) :
    ∀ i ≤ k, f i = g i := by
  have hd (i : ℕ) : i ≤ k → f i - g i = f 0 - g 0 := by
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      have h := hs i (by omega)
      have he := ih (by omega)
      omega
  intro i hi
  have hir := hd i hi
  have hrr := hd r hr
  omega

private theorem eq_of_next_steps {z : ℤ → ℝ} {f g : ℕ → ℤ} {k r : ℕ} (hr : r ≤ k)
    (ha : f r = g r) (hf : ∀ i < k, NextContact z (f i) (f (i + 1)))
    (hg : ∀ i < k, NextContact z (g i) (g (i + 1))) :
    ∀ i ≤ k, f i = g i := by
  have hright (i : ℕ) (hi : r ≤ i) : i ≤ k → f i = g i := by
    induction i, hi using Nat.le_induction with
    | base => exact fun _ => ha
    | succ i hi ih =>
      intro h
      have hfi := hf i (by omega)
      rw [ih (by omega)] at hfi
      exact nextContact_unique_right hfi (hg i (by omega))
  have hleft (i : ℕ) (hi : i ≤ r) : f (r - i) = g (r - i) := by
    induction i with
    | zero => simpa using ha
    | succ i ih =>
      have hn : r - (i + 1) + 1 = r - i := by omega
      have hfi := hf (r - (i + 1)) (by omega)
      have hgi := hg (r - (i + 1)) (by omega)
      rw [hn, ih (by omega)] at hfi
      rw [hn] at hgi
      exact nextContact_unique_left hfi hgi
  intro i hi
  by_cases h : r ≤ i
  · exact hright i h hi
  · have he : r - (r - i) = i := by omega
    simpa only [he] using hleft (r - i) (by omega)

theorem segment_skips_iff_faceWord {δ : ℝ} {a : ℤ} {E : ExpSample} {k : ℕ} (n : Fin k → ℕ)
    (r : ℕ) (hr : r ≤ k)
    (hs : ∀ i : ℤ, NextContact (bilateralPath δ E)
        (contactAt (bilateralPath δ E) a i) (contactAt (bilateralPath δ E) a (i + 1))) :
    (∀ i : Fin k, skippedAt δ a E (-(r : ℤ) + i.val) = n i) ↔
      E ∈ faceWordEvent δ (wordCut n a r) k := by
  let z := bilateralPath δ E
  let f (i : ℕ) := contactAt z a (-(r : ℤ) + i)
  let g := wordCut n a r
  have hfr : f r = a := by simp [f]
  have hgr : g r = a := wordCut_mark n a r
  have hf (i : ℕ) : NextContact z (f i) (f (i + 1)) := by
    have he : -(r : ℤ) + ((i + 1 : ℕ) : ℤ) = -(r : ℤ) + (i : ℤ) + 1 := by omega
    simpa only [f, he] using hs (-(r : ℤ) + i)
  have hskip (i : Fin k) : skippedAt δ a E (-(r : ℤ) + i.val) =
      (f (i.val + 1) - f i.val - 1).toNat := by
    simp only [skippedAt, f, z, Nat.cast_add, Nat.cast_one, add_assoc]
  constructor
  · intro h
    have hstep (i : ℕ) (hi : i < k) : f (i + 1) - f i = g (i + 1) - g i := by
      let j : Fin k := ⟨i, hi⟩
      have hj := h j
      rw [hskip] at hj
      have hf' := (hf i).1
      have hg' := wordCut_step n a r j
      change g (i + 1) = g i + (n j : ℤ) + 1 at hg'
      change (f (i + 1) - f i - 1).toNat = n j at hj
      omega
    have he := eq_of_present_steps hr (hfr.trans hgr.symm) hstep
    refine ⟨?_, fun i hi => ?_⟩
    · change SupportContact z univ (g 0)
      rw [← he 0 (Nat.zero_le _)]
      exact (hf 0).2.1
    · change NextContact z (g i) (g (i + 1))
      rw [← he i hi.le, ← he (i + 1) (by omega)]
      exact hf i
  · rintro ⟨_, h⟩ i
    have he := eq_of_next_steps hr (hfr.trans hgr.symm) (fun i _ => hf i) h
    rw [hskip, he i.val i.isLt.le, he (i.val + 1) (by omega)]
    dsimp [g]
    rw [wordCut_step]
    omega

/-- The Borel distribution on skipped-vertex counts, with length equal to the count plus one. -/
noncomputable def borelDistribution (δ : ℝ) : Measure ℕ :=
  Measure.count.withDensity (borelMass δ)

theorem borelDistribution_singleton (δ : ℝ) (n : ℕ) :
    borelDistribution δ {n} = borelMass δ n := by
  rw [borelDistribution, withDensity_apply _ (measurableSet_singleton _), lintegral_singleton]
  simp

theorem borelDistribution_isProbability {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) :
    IsProbabilityMeasure (borelDistribution δ) := by
  constructor
  rw [borelDistribution, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, lintegral_count, borelMass_normalized hδ hδ']

theorem segment_skip_law {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) (a : ℤ)
    (k r : ℕ) (hr : r ≤ k) :
    (palmMeasure δ a).map (fun E => fun i : Fin k => skippedAt δ a E (-(r : ℤ) + i.val)) =
      Measure.pi (fun _ : Fin k => borelDistribution δ) := by
  let : IsProbabilityMeasure (borelDistribution δ) := borelDistribution_isProbability hδ hδ'
  apply Measure.ext_of_singleton
  intro n
  rw [Measure.map_apply (measurable_pi_iff.mpr fun i => measurable_skippedAt δ a _) (measurableSet_singleton _)]
  have hAE : ((fun E => fun i : Fin k => skippedAt δ a E (-(r : ℤ) + i.val)) ⁻¹' {n}) =ᵐ[palmMeasure δ a]
      faceWordEvent δ (wordCut n a r) k := by
    filter_upwards [palmMeasure_ae_consecutive hδ' a] with E hE
    apply propext
    rw [Set.mem_preimage, Set.mem_singleton_iff, funext_iff]
    exact segment_skips_iff_faceWord n r hr hE
  rw [measure_congr hAE]
  have h := borel_palm_renewal n hδ hδ' (wordCut_mono n a r) (wordCut_step n a r) r hr
  rw [wordCut_mark] at h
  rw [h, ← Set.univ_pi_singleton, Measure.pi_pi]
  simp only [borelDistribution_singleton]

end BorelRenewal
