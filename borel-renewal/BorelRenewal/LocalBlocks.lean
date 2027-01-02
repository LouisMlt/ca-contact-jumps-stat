module

public import BorelRenewal.LocalPatterns
import Mathlib.Topology.Order.Lattice

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

@[expose] public section

namespace BorelRenewal

theorem continuous_exteriorOffset {Q : ℕ} (δ : ℝ) :
    Continuous (exteriorOffset (Q := Q) δ) :=
  Continuous.finset_sup'_apply Finset.univ_nonempty (fun _ _ => (continuous_finitePath δ _).div_const _)

theorem continuous_localSignedMargin (δ : ℝ) (Q : ℕ) (c : ℤ) :
    Continuous (localSignedMargin δ Q c) := by
  have hl : Continuous (fun E : ExpSample => leftChart E c Q) :=
    continuous_pi fun _ => continuous_apply _
  have hr : Continuous (fun E : ExpSample => rightChart E c Q) :=
    continuous_pi fun _ => continuous_apply _
  exact (continuous_apply _).sub ((continuous_const.add
    ((continuous_exteriorOffset δ).comp hl)).add ((continuous_exteriorOffset δ).comp hr))

def readGapBlock (lo : ℤ) (r : ℕ) (E : ExpSample) : Chart r :=
  fun j => E (lo + (j.val : ℤ))

def extendGapBlock (lo : ℤ) {r : ℕ} (g : Chart r) (j : ℤ) : ℝ :=
  if h : lo ≤ j ∧ j < lo + (r : ℤ) then
    g ⟨(j - lo).toNat, (Int.toNat_lt (sub_nonneg.mpr h.1)).2 (sub_lt_iff_lt_add'.2 h.2)⟩
  else 0

theorem continuous_extendGapBlock (lo : ℤ) (r : ℕ) :
    Continuous (extendGapBlock lo (r := r)) := by
  apply continuous_pi
  intro j
  by_cases h : lo ≤ j ∧ j < lo + (r : ℤ)
  · simpa only [extendGapBlock, dite_eq_left h] using (continuous_apply
      (⟨(j - lo).toNat, by omega⟩ : Fin r) : Continuous fun g : Chart r => g _)
  · simpa only [extendGapBlock, dite_eq_right h] using (continuous_const : Continuous fun _ : Chart r => (0 : ℝ))

theorem extend_readGapBlock {lo j : ℤ} {r : ℕ} (E : ExpSample)
    (hl : lo ≤ j) (hr : j < lo + (r : ℤ)) : extendGapBlock lo (readGapBlock lo r E) j = E j := by
  rw [extendGapBlock, dite_eq_left ⟨hl, hr⟩]
  unfold readGapBlock
  congr 1
  change lo + ((j - lo).toNat : ℤ) = j
  omega

theorem localSignedMargin_extend_readGapBlock (δ : ℝ) (Q : ℕ) {lo x : ℤ} {r : ℕ}
    (hl : lo ≤ x - (Q : ℤ) + 1) (hr : x + (Q : ℤ) + 1 < lo + (r : ℤ)) (E : ExpSample) :
    localSignedMargin δ Q x (extendGapBlock lo (readGapBlock lo r E)) = localSignedMargin δ Q x E := by
  have hleft : leftChart (extendGapBlock lo (readGapBlock lo r E)) x Q = leftChart E x Q := by
    funext j
    exact extend_readGapBlock E (by have := j.isLt; omega) (by omega)
  have hright : rightChart (extendGapBlock lo (readGapBlock lo r E)) x Q = rightChart E x Q := by
    funext j
    exact extend_readGapBlock E (by omega) (by have := j.isLt; omega)
  rw [localSignedMargin, localSignedMargin, hleft, hright,
    extend_readGapBlock E (by omega) (by omega)]

theorem readGapBlock_measurePreserving (lo : ℤ) (r : ℕ) :
    MeasurePreserving (readGapBlock lo r) bilateralExp (iidExp r) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have h : Function.Injective (fun j : Fin r => lo + (j.val : ℤ)) := by
    intro a b hab
    change lo + (a.val : ℤ) = lo + (b.val : ℤ) at hab
    exact Fin.ext (by omega)
  change MeasurePreserving (fun E : ExpSample => fun j : Fin r => E (lo + (j.val : ℤ)))
    bilateralExp (iidExp r)
  simpa only [Measure.infinitePi_eq_pi, iidExp] using bilateral_read _ h

/-- Simultaneous fixed-radius signed margins read from one consecutive block
of gaps. All roots share the same coordinates on overlapping windows. -/
noncomputable def gapBlockSignedMargins {ι : Type*} (δ : ℝ) (Q : ℕ) (lo : ℤ) (r : ℕ)
    (root : ι → ℤ) (g : Chart r) : ι → ℝ :=
  fun i => localSignedMargin δ Q (root i) (extendGapBlock lo g)

theorem continuous_gapBlockSignedMargins {ι : Type*} (δ : ℝ) (Q : ℕ) (lo : ℤ) (r : ℕ)
    (root : ι → ℤ) : Continuous (gapBlockSignedMargins δ Q lo r root) :=
  continuous_pi fun i => (continuous_localSignedMargin δ Q (root i)).comp
    (continuous_extendGapBlock lo r)

theorem measure_map_gapBlockSignedMargins {ι : Type*} (δ : ℝ) (Q : ℕ) (lo : ℤ) (r : ℕ)
    (root : ι → ℤ) (hl : ∀ i, lo ≤ root i - (Q : ℤ) + 1)
    (hr : ∀ i, root i + (Q : ℤ) + 1 < lo + (r : ℤ)) :
    Measure.map (gapBlockSignedMargins δ Q lo r root) (iidExp r) =
      Measure.map (fun E i => localSignedMargin δ Q (root i) E) bilateralExp := by
  let f := gapBlockSignedMargins δ Q lo r root
  have hf : Measurable f := measurable_pi_iff.mpr fun i =>
    (measurable_localSignedMargin δ Q (root i)).comp (measurable_pi_iff.mpr fun j => by
      by_cases h : lo ≤ j ∧ j < lo + (r : ℤ)
      · simpa only [extendGapBlock, dite_eq_left h] using measurable_pi_apply (⟨(j - lo).toNat, by omega⟩ : Fin r)
      · simpa only [extendGapBlock, dite_eq_right h] using measurable_const)
  have hread := readGapBlock_measurePreserving lo r
  change Measure.map f (iidExp r) = _
  rw [← hread.map_eq, Measure.map_map hf hread.measurable]
  congr 1
  funext E i
  exact localSignedMargin_extend_readGapBlock δ Q (hl i) (hr i) E

end BorelRenewal
