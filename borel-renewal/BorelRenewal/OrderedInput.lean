module

public import BorelRenewal.Model
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

@[expose] public section

namespace BorelRenewal

abbrev Inputs {k : ℕ} (n : Fin (k + 1) → ℕ) :=
  (Σ b, Fin (n b)) ⊕ Fin k

def inputBlock {k : ℕ} {n : Fin (k + 1) → ℕ} : Inputs n → ℕ
  | .inl ⟨b, _⟩ => b.val
  | .inr b => b.val

/-- Zero-based index of each original exponential variable. -/
def inputIndex {k : ℕ} {n : Fin (k + 1) → ℕ} (cut : ℕ → ℕ) : Inputs n → ℕ
  | .inl ⟨b, i⟩ => cut b.val + i.val
  | .inr b => cut (b.val + 1) - 1

theorem inputIndex_bounds {k : ℕ} {n : Fin (k + 1) → ℕ}
    {cut : ℕ → ℕ} (hlen : ∀ b : Fin (k + 1), cut (b.val + 1) = cut b.val + n b + 1)
    (i : Inputs n) :
    cut (inputBlock i) ≤ inputIndex cut i ∧
      inputIndex cut i + 1 ≤ cut (inputBlock i + 1) := by
  rcases i with ⟨b, j⟩ | b
  · simp only [inputIndex, inputBlock, hlen b]
    omega
  · have h := hlen b.castSucc
    change cut (b.val + 1) = cut b.val + n b.castSucc + 1 at h
    simp only [inputIndex, inputBlock, h]
    omega

theorem inputIndex_lt {k : ℕ} {n : Fin (k + 1) → ℕ}
    {cut : ℕ → ℕ} (hmono : StrictMono cut)
    (hlen : ∀ b : Fin (k + 1), cut (b.val + 1) = cut b.val + n b + 1)
    (i : Inputs n) :
    inputIndex cut i < cut (k + 1) - 1 := by
  rcases i with ⟨b, j⟩ | b
  · have hb := hmono.monotone (show b.val + 1 ≤ k + 1 by omega)
    have h := hlen b
    simp only [inputIndex]
    omega
  · have hb := hmono (show b.val + 1 < k + 1 by omega)
    have ht : 0 < cut (b.val + 1) := (Nat.zero_le _).trans_lt (hmono (Nat.lt_succ_self _))
    simp only [inputIndex]
    omega

noncomputable def inputEquiv {k : ℕ} {n : Fin (k + 1) → ℕ} (cut : ℕ → ℕ)
    (h0 : cut 0 = 0) (hmono : StrictMono cut)
    (hlen : ∀ b : Fin (k + 1), cut (b.val + 1) = cut b.val + n b + 1) :
    Inputs n ≃ Fin (cut (k + 1) - 1) := by
  let f (i : Inputs n) : Fin (cut (k + 1) - 1) :=
    ⟨inputIndex cut i, inputIndex_lt hmono hlen i⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j hij
    have he : inputIndex cut i = inputIndex cut j := congrArg Fin.val hij
    have hi := inputIndex_bounds hlen i
    have hj := inputIndex_bounds hlen j
    have hblock : inputBlock i = inputBlock j := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have hm : cut (inputBlock i + 1) ≤ cut (inputBlock j) := hmono.monotone (by omega)
        omega
      · have hm : cut (inputBlock j + 1) ≤ cut (inputBlock i) := hmono.monotone (by omega)
        omega
    rcases i with ⟨b, a⟩ | b <;> rcases j with ⟨d, c⟩ | d
    · have hbd : b = d := Fin.ext hblock
      subst d
      have hac : a = c := Fin.ext (Nat.add_left_cancel he)
      subst c
      rfl
    · have hbd : b = d.castSucc := Fin.ext hblock
      subst b
      have hd := hlen d.castSucc
      change cut (d.val + 1) = cut d.val + n d.castSucc + 1 at hd
      change cut d.val + a.val = cut (d.val + 1) - 1 at he
      omega
    · have hbd : b.castSucc = d := Fin.ext hblock
      subst d
      have hb := hlen b.castSucc
      change cut (b.val + 1) = cut b.val + n b.castSucc + 1 at hb
      change cut (b.val + 1) - 1 = cut b.val + c.val at he
      omega
    · have hbd : b = d := Fin.ext hblock
      subst d
      rfl
  · intro j
    have hex : ∃ b : ℕ, j.val < cut (b + 1) := ⟨k, by omega⟩
    let b := Nat.find hex
    have hright : j.val < cut (b + 1) := Nat.find_spec hex
    have hk : b ≤ k := Nat.find_min' hex (by omega)
    have hleft : cut b ≤ j.val := by
      by_cases hb : b = 0
      · simp [hb, h0]
      · have hprev : b - 1 < b := by omega
        have h := Nat.find_min hex hprev
        have hb' : b - 1 + 1 = b := by omega
        rw [hb'] at h
        omega
    let bi : Fin (k + 1) := ⟨b, by omega⟩
    have h := hlen bi
    change cut (b + 1) = cut b + n bi + 1 at h
    by_cases hin : j.val < cut b + n bi
    · let i : Fin (n bi) := ⟨j.val - cut b, by omega⟩
      refine ⟨.inl ⟨bi, i⟩, Fin.ext ?_⟩
      change cut b + (j.val - cut b) = j.val
      omega
    · have hb : b < k := by
        by_contra hbk
        have hb' : b = k := by omega
        have hbound := j.isLt
        have hcut : cut (b + 1) = cut (k + 1) := congrArg (fun i => cut (i + 1)) hb'
        omega
      let i : Fin k := ⟨b, hb⟩
      refine ⟨.inr i, Fin.ext ?_⟩
      change cut (b + 1) - 1 = j.val
      omega

/-- Read all internal increments and all boundary increments from the ordered sample. -/
noncomputable def readInput {k N : ℕ} {n : Fin (k + 1) → ℕ}
    (e : Inputs n ≃ Fin N) (x : Chart N) : Blocks n × Chart k :=
  (fun b i => x (e (.inl ⟨b, i⟩)), fun b => x (e (.inr b)))

private def joinInput {k N : ℕ} {n : Fin (k + 1) → ℕ}
    (e : Inputs n ≃ Fin N) (x : Blocks n × Chart k) (i : Fin N) : ℝ :=
  Sum.elim (fun b => x.1 b.1 b.2) x.2 (e.symm i)

theorem readInput_measurePreserving {k N : ℕ} {n : Fin (k + 1) → ℕ}
    (e : Inputs n ≃ Fin N) : MeasurePreserving (readInput e) (iidExp N) (partitionInput n) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hread : Measurable (readInput e) := by unfold readInput; fun_prop
  have hjoin : Measurable (joinInput e) := by
    apply measurable_pi_iff.mpr
    intro i
    unfold joinInput
    cases e.symm i <;> dsimp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  have hright : readInput e ∘ joinInput e = id := by
    funext x
    apply Prod.ext
    · funext b i
      simp [readInput, joinInput]
    · funext b
      simp [readInput, joinInput]
  have hmap : (partitionInput n).map (joinInput e) = iidExp N := by
    symm
    unfold iidExp
    refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply hjoin (MeasurableSet.pi countable_univ (fun i _ => hs i))]
    have hpre : joinInput e ⁻¹' univ.pi s =
        univ.pi (fun b => univ.pi (fun i => s (e (.inl ⟨b, i⟩)))) ×ˢ
          univ.pi (fun b => s (e (.inr b))) := by
      ext x
      change (∀ j ∈ univ, joinInput e x j ∈ s j) ↔
        (∀ b ∈ univ, ∀ i ∈ univ, x.1 b i ∈ s (e (.inl ⟨b, i⟩))) ∧
        ∀ b ∈ univ, x.2 b ∈ s (e (.inr b))
      simp only [mem_univ, forall_const]
      rw [← e.forall_congr_right]
      simp [joinInput, Sum.forall, Sigma.forall]
    unfold partitionInput
    rw [hpre, Measure.prod_prod, Measure.pi_pi, iidExp, Measure.pi_pi]
    simp_rw [iidExp, Measure.pi_pi, ← Fintype.prod_sigma']
    let f (i : Fin N) := expMeasure 1 (s i)
    calc
      _ = ∏ i : Inputs n, f (e i) := (Fintype.prod_sum_type (fun i => f (e i))).symm
      _ = _ := e.prod_comp f
  refine ⟨hread, ?_⟩
  rw [← hmap, Measure.map_map hread hjoin, hright, Measure.map_id]

theorem iidExp_ae_nonnegative (N : ℕ) :
    ∀ᵐ x ∂iidExp N, ∀ i, 0 ≤ x i := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hs : {x : Chart N | ∀ i, 0 ≤ x i} = univ.pi (fun _ => Ici (0 : ℝ)) := by
    ext x
    simp [Pi.le_def]
  have htail : expMeasure 1 (Ici 0) = 1 := by
    rw [← compl_Iio, measure_compl measurableSet_Iio (measure_ne_top _ _), measure_univ,
      expMeasure_one_eq_withDensity, withDensity_apply _ measurableSet_Iio,
      lintegral_exponentialPDF_of_nonpos le_rfl, tsub_zero]
  rw [ae_iff_measure_eq]
  · rw [hs, measure_univ, iidExp, Measure.pi_pi]
    simp [htail]
  · rw [hs]
    exact (MeasurableSet.pi countable_univ (fun _ _ => measurableSet_Ici)).nullMeasurableSet

/-- The specified consecutive chords of the original ordered integrated path
form a finite least concave majorant with strictly decreasing face slopes. -/
theorem ordered_partition_probability {k : ℕ} (n : Fin (k + 1) → ℕ)
    (δ : ℝ) (hδ : 0 ≤ δ) (cut : ℕ → ℕ) (h0 : cut 0 = 0) (hmono : StrictMono cut)
    (hlen : ∀ b : Fin (k + 1), cut (b.val + 1) = cut b.val + n b + 1) :
    iidExp (cut (k + 1) - 1) {u | ChordPartition (finitePath δ u) cut (k + 1)} =
      ENNReal.ofReal (Real.exp (-((cut (k + 1) - 1 : ℕ) : ℝ) * δ)) *
        ∏ b, blockWeight b (n b) δ := by
  let N := cut (k + 1) - 1
  let e := inputEquiv cut h0 hmono hlen
  have ha : {u : Chart N | ChordPartition (finitePath δ u) cut (k + 1)} =ᵐ[iidExp N]
      readInput e ⁻¹' partitionEvent n δ := by
    filter_upwards [iidExp_ae_nonnegative N] with u hu
    let E (t : ℕ) := if ht : t < N then u ⟨t, ht⟩ else 0
    have hw : IntegratedWalk δ E (finiteSlope δ u) (finitePath δ u) := fun _ => ⟨rfl, rfl⟩
    have hE (t : ℕ) : 0 ≤ E t := by
      unfold E
      split_ifs
      · exact hu _
      · exact le_rfl
    have hine (i : Inputs n) : E (inputIndex cut i) = u (e i) := by
      unfold E
      rw [dite_eq_left (inputIndex_lt hmono hlen i)]
      congr 1
    have he : readInput e u = (internalOf n cut E, boundaryOf k cut E) := by
      apply Prod.ext
      · funext b i
        exact (hine (.inl ⟨b, i⟩)).symm
      · funext b
        exact (hine (.inr b)).symm
    apply propext
    change ChordPartition (finitePath δ u) cut (k + 1) ↔ readInput e u ∈ partitionEvent n δ
    rw [he]
    exact (partitionEvent_iff_chordPartition n hw cut h0 hmono hlen hE).symm
  rw [measure_congr ha, (readInput_measurePreserving e).measure_preimage
    (measurableSet_partitionEvent n δ).nullMeasurableSet, finite_partition_probability n δ hδ]
  have hcard := Fintype.card_congr e
  have hN : (∑ b, n b) + k = N := by
    simpa [N, Inputs] using hcard
  have hn : (k : ℝ) + ∑ b, (n b : ℝ) = (N : ℝ) := by
    exact_mod_cast (add_comm k _).trans hN
  rw [hn]

theorem finite_hull_probability {k : ℕ} (n : Fin (k + 1) → ℕ)
    (δ : ℝ) (hδ : 0 ≤ δ) (cut : ℕ → ℕ) (h0 : cut 0 = 0) (hmono : StrictMono cut)
    (hlen : ∀ b : Fin (k + 1), cut (b.val + 1) = cut b.val + n b + 1) :
    iidExp (cut (k + 1) - 1) {u | HasSpecifiedFaces (finitePath δ u) cut (k + 1)} =
      ENNReal.ofReal (Real.exp (-((cut (k + 1) - 1 : ℕ) : ℝ) * δ)) *
        ∏ b, blockWeight b (n b) δ := by
  simp_rw [← chordPartition_iff_specifiedFaces h0 hmono (Nat.succ_pos k)]
  exact ordered_partition_probability n δ hδ cut h0 hmono hlen

end BorelRenewal
