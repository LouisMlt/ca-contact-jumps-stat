module

public import BorelRenewal.Sequences
public import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FunProp

open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

@[expose] public section

namespace BorelRenewal

private theorem skip_restrict_law {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) (a : ℤ) (s : Finset ℤ) :
    (palmMeasure δ a).map (fun E => fun j : s => skippedAt δ a E j.val) =
      Measure.pi (fun _ : s => borelDistribution δ) := by
  let : IsProbabilityMeasure (borelDistribution δ) := borelDistribution_isProbability hδ hδ'
  classical
  let r := s.sup fun j => j.natAbs
  let k := 2 * r + 1
  have hbound (j : s) : -(r : ℤ) ≤ j.val ∧ j.val ≤ (r : ℤ) := by
    have hr : j.val.natAbs ≤ r := Finset.le_sup (f := fun i => i.natAbs) j.property
    have hr' : (j.val.natAbs : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
    have hj := Int.le_natAbs (a := j.val)
    have hj' := Int.le_natAbs (a := -j.val)
    rw [Int.natAbs_neg] at hj'
    omega
  let e (j : s) : Fin k := ⟨(j.val + (r : ℤ)).toNat, by
    have h := hbound j
    dsimp [k]
    omega⟩
  have he (j : s) : -(r : ℤ) + (e j).val = j.val := by
    have h := (hbound j).1
    change -(r : ℤ) + (((j.val + (r : ℤ)).toNat : ℕ) : ℤ) = j.val
    omega
  have hinj : Function.Injective e := by
    intro i j hij
    apply Subtype.ext
    rw [← he i, ← he j, hij]
  let f (E : ExpSample) (j : Fin k) := skippedAt δ a E (-(r : ℤ) + j.val)
  let g (x : Fin k → ℕ) (j : s) := x (e j)
  have hcomp : (fun E => fun j : s => skippedAt δ a E j.val) = g ∘ f := by
    funext E j
    simp [g, f, he]
  have hgm : Measurable g := measurable_pi_iff.mpr fun _ => measurable_pi_apply _
  have hfm : Measurable f := measurable_pi_iff.mpr fun _ => measurable_skippedAt δ a _
  have hmap := Measure.map_infinitePi_infinitePi_of_inj
    (Ω := fun _ : Fin k => ℕ) (P := fun _ => borelDistribution δ) hinj
  simp only [Measure.infinitePi_eq_pi] at hmap
  rw [hcomp, ← Measure.map_map hgm hfm, segment_skip_law hδ hδ' a k r (by dsimp [k]; omega)]
  exact hmap

/-- The entire bilateral sequence of successive skipped-vertex counts, under
Palm conditioning, has the product of the explicit Borel masses. -/
theorem palm_borel_product {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) (a : ℤ) :
    (palmMeasure δ a).map (skippedAt δ a) =
      Measure.infinitePi (fun _ : ℤ => borelDistribution δ) := by
  let : IsProbabilityMeasure (borelDistribution δ) := borelDistribution_isProbability hδ hδ'
  classical
  apply Measure.eq_infinitePi
  intro s t ht
  have hm : Measurable (skippedAt δ a) :=
    measurable_pi_iff.mpr fun i => measurable_skippedAt δ a i
  have hm' : Measurable (fun E => fun j : s => skippedAt δ a E j.val) :=
    measurable_pi_iff.mpr fun i => measurable_skippedAt δ a i.val
  let T : Set (s → ℕ) := univ.pi fun j => t j.val
  have ht' : MeasurableSet T := MeasurableSet.pi countable_univ fun j _ => ht j.val
  have hpre : (skippedAt δ a) ⁻¹' Set.pi (s : Set ℤ) t =
      (fun E => fun j : s => skippedAt δ a E j.val) ⁻¹' T := by
    ext E
    simp [T, Set.mem_pi]
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet (fun i _ => ht i)), hpre,
    ← Measure.map_apply hm' ht', skip_restrict_law hδ hδ' a s]
  unfold T
  rw [Measure.pi_pi]
  exact Finset.prod_attach (f := fun i => borelDistribution δ (t i)) s

theorem palm_borel_marginal {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) (a i : ℤ) :
    (palmMeasure δ a).map (fun E => skippedAt δ a E i) = borelDistribution δ := by
  let : IsProbabilityMeasure (borelDistribution δ) := borelDistribution_isProbability hδ hδ'
  have hm : Measurable (skippedAt δ a) :=
    measurable_pi_iff.mpr fun j => measurable_skippedAt δ a j
  rw [show (fun E => skippedAt δ a E i) = (fun w : ℤ → ℕ => w i) ∘ skippedAt δ a from rfl,
    ← Measure.map_map (measurable_pi_apply i) hm, palm_borel_product hδ hδ' a,
    Measure.infinitePi_map_eval]

theorem palm_borel_iid {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) (a : ℤ) :
    iIndepFun (fun i E => skippedAt δ a E i) (palmMeasure δ a) := by
  let : IsProbabilityMeasure (palmMeasure δ a) := palmMeasure_isProbability hδ hδ' a
  apply (iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => measurable_skippedAt δ a i)).2
  simp_rw [palm_borel_marginal hδ hδ' a]
  exact palm_borel_product hδ hδ' a

/-- The complete left and right gap sequences are independent under Palm conditioning. -/
theorem palm_borel_halves_independent {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) (a : ℤ) :
    IndepFun (fun E (i : ℕ) => skippedAt δ a E (-(i : ℤ) - 1))
      (fun E (i : ℕ) => skippedAt δ a E (i : ℤ)) (palmMeasure δ a) := by
  let L : Set ℤ := Iio 0
  let R : Set ℤ := Ici 0
  have hLR : Disjoint L R := by
    apply Set.disjoint_left.mpr
    intro i hL hR
    change i < 0 at hL
    change 0 ≤ i at hR
    omega
  let left (i : ℕ) : L := ⟨-(i : ℤ) - 1, show -(i : ℤ) - 1 < 0 by omega⟩
  let right (i : ℕ) : R := ⟨(i : ℤ), show (0 : ℤ) ≤ i by omega⟩
  have hi := iIndepFun.indepFun_set L R hLR (palm_borel_iid hδ hδ' a)
    (fun i => measurable_skippedAt δ a i)
  exact hi.comp (measurable_pi_iff.mpr fun i => measurable_pi_apply (left i))
    (measurable_pi_iff.mpr fun i => measurable_pi_apply (right i))

noncomputable def borelLengthDistribution (δ : ℝ) : Measure ℕ :=
  (borelDistribution δ).map Nat.succ

noncomputable def faceLengthAt (δ : ℝ) (a : ℤ) (E : ExpSample) (i : ℤ) : ℕ :=
  skippedAt δ a E i + 1

theorem borelLengthDistribution_singleton (δ : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    borelLengthDistribution δ {m} =
      ENNReal.ofReal (Real.exp (-δ * (m : ℝ)) * (δ * (m : ℝ)) ^ (m - 1) / m.factorial) := by
  have he : Nat.succ ⁻¹' ({m} : Set ℕ) = {m - 1} := by
    ext n
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    omega
  rw [borelLengthDistribution, Measure.map_apply (measurable_of_countable Nat.succ)
    (measurableSet_singleton _), he, borelDistribution_singleton, borelMass,
    show m - 1 + 1 = m by omega]

/-- The bilateral sequence of successive positive face lengths has the Borel
product distribution under conditioning on a contact at the marked vertex. -/
theorem palm_borel_faceLength_product {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) (a : ℤ) :
    (palmMeasure δ a).map (faceLengthAt δ a) =
      Measure.infinitePi (fun _ : ℤ => borelLengthDistribution δ) := by
  let : IsProbabilityMeasure (borelDistribution δ) := borelDistribution_isProbability hδ hδ'
  let T (w : ℤ → ℕ) (i : ℤ) := Nat.succ (w i)
  have hm : Measurable T := measurable_pi_iff.mpr fun i =>
    (measurable_of_countable Nat.succ).comp (measurable_pi_apply i)
  have hs : Measurable (skippedAt δ a) := measurable_pi_iff.mpr fun i => measurable_skippedAt δ a i
  rw [show faceLengthAt δ a = T ∘ skippedAt δ a from rfl, ← Measure.map_map hm hs,
    palm_borel_product hδ hδ' a]
  exact Measure.infinitePi_map_pi _ (fun _ => measurable_of_countable Nat.succ)

end BorelRenewal
