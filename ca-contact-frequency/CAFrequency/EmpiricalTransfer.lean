module

public import CAFrequency.ContactSaturation
public import CAFrequency.PrimeGapProduct
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace CAFrequency

noncomputable section

theorem integral_empiricalProbability {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (a : ℕ → Ω) (N : ℕ) (f : Ω → ℝ) :
    ∫ x, f x ∂(empiricalProbability a N : Measure Ω) =
      prefixMean (f ∘ a) (N + 1) := by
  change ∫ x, f x ∂(((N + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (N + 1),
    Measure.dirac (a i)) = _
  rw [integral_smul_measure, integral_finsetSum_measure (fun i _ => integrable_dirac (by simp))]
  simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul,
    prefixMean, Function.comp_apply]

theorem measureReal_empiricalProbability {Ω : Type*} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (a : ℕ → Ω) (N : ℕ) {S : Set Ω} (hS : MeasurableSet S) :
    (empiricalProbability a N : Measure Ω).real S =
      prefixMean (indicator (fun i => a i ∈ S)) (N + 1) := by
  rw [← integral_indicator_one hS, integral_empiricalProbability]
  congr 1

/-- Partial matchings between equal prefixes. The matching may depend on the
desired accuracy, but both empirical measures use the full prefix. -/
def PrefixMatching {Ω : Type*} [PseudoMetricSpace Ω] (a b : ℕ → Ω) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
    ∃ (G : Finset ℕ) (p : ℕ → ℕ),
      G ⊆ Finset.range (N + 1) ∧ G.image p ⊆ Finset.range (N + 1) ∧
      Set.InjOn p (↑G : Set ℕ) ∧
      (N + 1 : ℝ) - (G.card : ℝ) ≤ ε * (N + 1 : ℝ) ∧
      ∀ i ∈ G, dist (a i) (b (p i)) ≤ ε

private theorem abs_sum_le_card_mul {ι : Type*} (F : Finset ι) (f : ι → ℝ)
    {C : ℝ} (h : ∀ i ∈ F, |f i| ≤ C) : |∑ i ∈ F, f i| ≤ (F.card : ℝ) * C := by
  calc
    _ ≤ ∑ i ∈ F, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum h

private theorem prefixMean_error_of_matching {Ω : Type*} [PseudoMetricSpace Ω]
    {a b : ℕ → Ω} (f : Ω → ℝ) {C ε : ℝ} {K : NNReal} (hε : 0 ≤ ε)
    (hC : ∀ x y, dist (f x) (f y) ≤ C) (hK : LipschitzWith K f) (N : ℕ)
    (G : Finset ℕ) (p : ℕ → ℕ) (hG : G ⊆ Finset.range (N + 1))
    (hp : G.image p ⊆ Finset.range (N + 1)) (hinj : Set.InjOn p (↑G : Set ℕ))
    (hcard : (N + 1 : ℝ) - (G.card : ℝ) ≤ ε * (N + 1 : ℝ))
    (hclose : ∀ i ∈ G, dist (a i) (b (p i)) ≤ ε) :
    |prefixMean (f ∘ a) (N + 1) - prefixMean (f ∘ b) (N + 1)| ≤
      ((K : ℝ) + 2 * C) * ε := by
  classical
  let S := Finset.range (N + 1)
  let T := G.image p
  let x (i : ℕ) := f (a i) - f (a 0)
  let y (i : ℕ) := f (b i) - f (a 0)
  have hC0 := (dist_nonneg (x := f (a 0)) (y := f (a 0))).trans (hC _ _)
  have hM : (∑ i ∈ T, y i) = ∑ i ∈ G, y (p i) :=
    Finset.sum_image (fun _ hi _ hj hp => hinj hi hj hp)
  have hrestG : ((S \ G).card : ℝ) ≤ ε * (N + 1 : ℝ) := by
    rw [Finset.card_sdiff_of_subset hG, Nat.cast_sub (Finset.card_le_card hG), Finset.card_range]
    push_cast
    exact hcard
  have hcardT : T.card = G.card := Finset.card_image_of_injOn hinj
  have hrestT : ((S \ T).card : ℝ) ≤ ε * (N + 1 : ℝ) := by
    rw [Finset.card_sdiff_of_subset hp, Nat.cast_sub (Finset.card_le_card hp), hcardT, Finset.card_range]
    push_cast
    exact hcard
  have hcardG : (G.card : ℝ) ≤ (N + 1 : ℝ) := by
    exact_mod_cast (Finset.card_le_card hG).trans_eq (Finset.card_range _)
  have hsum : (∑ i ∈ S, f (a i)) - ∑ i ∈ S, f (b i) =
      (∑ i ∈ G, (x i - y (p i))) + (∑ i ∈ S \ G, x i) - (∑ i ∈ S \ T, y i) := by
    have hf : (∑ i ∈ S, f (a i)) - ∑ i ∈ S, f (b i) = (∑ i ∈ S, x i) - ∑ i ∈ S, y i := by
      simp only [x, y, Finset.sum_sub_distrib]
      ring
    have hxS : (∑ i ∈ S, x i) = (∑ i ∈ S \ G, x i) + (∑ i ∈ G, x i) :=
      (Finset.sum_sdiff hG).symm
    have hyS : (∑ i ∈ S, y i) = (∑ i ∈ S \ T, y i) + (∑ i ∈ T, y i) :=
      (Finset.sum_sdiff hp).symm
    rw [hf, hxS, hyS, hM]
    simp only [Finset.sum_sub_distrib]
    ring
  have hpairs := abs_sum_le_card_mul G (fun i => x i - y (p i)) (C := (K : ℝ) * ε) (by
    intro i hi
    have h := (hK.dist_le_mul (a i) (b (p i))).trans
      (mul_le_mul_of_nonneg_left (hclose i hi) (NNReal.coe_nonneg K))
    simpa only [x, y, sub_sub_sub_cancel_right, Real.dist_eq] using h)
  have hx := abs_sum_le_card_mul (S \ G) x (C := C) (fun i _ => by
    simpa only [x, Real.dist_eq] using hC (a i) (a 0))
  have hy := abs_sum_le_card_mul (S \ T) y (C := C) (fun i _ => by
    simpa only [y, Real.dist_eq] using hC (b i) (a 0))
  have hraw : |(∑ i ∈ S, f (a i)) - ∑ i ∈ S, f (b i)| ≤
      (N + 1 : ℝ) * (((K : ℝ) + 2 * C) * ε) := by
    rw [hsum]
    refine (abs_sub _ _).trans ?_
    have h := add_le_add (add_le_add (hpairs.trans
      (mul_le_mul_of_nonneg_right hcardG (mul_nonneg (NNReal.coe_nonneg K) hε)))
      (hx.trans (mul_le_mul_of_nonneg_right hrestG hC0)))
      (hy.trans (mul_le_mul_of_nonneg_right hrestT hC0))
    refine (add_le_add (abs_add_le _ _) le_rfl).trans (h.trans_eq ?_)
    ring
  have hpos : 0 < (N + 1 : ℝ) := by positivity
  simp only [prefixMean, Function.comp_apply, Nat.cast_succ, ← mul_sub, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr hpos.le)]
  rw [mul_comm, ← div_eq_mul_inv]
  exact (div_le_iff₀ hpos).mpr (hraw.trans_eq (mul_comm _ _))

theorem empiricalProbability_tendsto_of_prefixMatching {Ω : Type*} [PseudoMetricSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [MeasurableSingletonClass Ω]
    {a b : ℕ → Ω} {μ : ProbabilityMeasure Ω} (hm : PrefixMatching a b)
    (hb : Tendsto (empiricalProbability b) atTop (𝓝 μ)) :
    Tendsto (empiricalProbability a) atTop (𝓝 μ) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  rintro f ⟨C, hC⟩ ⟨K, hK⟩
  have h := tendsto_iff_forall_lipschitz_integral_tendsto.mp hb f ⟨C, hC⟩ ⟨K, hK⟩
  simp_rw [integral_empiricalProbability] at h ⊢
  have hd : Tendsto (fun N => prefixMean (f ∘ a) (N + 1) - prefixMean (f ∘ b) (N + 1))
      atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    refine tendsto_order.2 ⟨fun x hx => Eventually.of_forall (fun _ => hx.trans_le (abs_nonneg _)), ?_⟩
    intro ε hε
    have hC0 : 0 ≤ C := by have := hC (a 0) (a 0); simpa using this
    let M := (K : ℝ) + 2 * C
    have hM : 0 ≤ M := by dsimp [M]; positivity
    let η := ε / (2 * (M + 1))
    have hη : 0 < η := by dsimp [η]; positivity
    have hlt : M * η < ε := by
      dsimp [η]
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < 2 * (M + 1))]
      nlinarith only [mul_nonneg hM hε.le, hε]
    filter_upwards [hm η hη] with N hN
    obtain ⟨G, p, hG, hp, hi, hc, hnear⟩ := hN
    exact (prefixMean_error_of_matching f hη.le hC hK N G p hG hp hi hc hnear).trans_lt hlt
  simpa only [add_zero, add_sub_cancel] using h.add hd

theorem empiricalProbability_tendsto_iff_shift {Ω : Type*} [PseudoMetricSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [MeasurableSingletonClass Ω]
    (a : ℕ → Ω) (d : ℕ) {μ : ProbabilityMeasure Ω} :
    Tendsto (empiricalProbability a) atTop (𝓝 μ) ↔
      Tendsto (empiricalProbability (fun i => a (i + d))) atTop (𝓝 μ) := by
  classical
  have hmatch : PrefixMatching a (fun i => a (i + d)) := by
    intro ε hε
    have hd := (Tendsto.const_mul_atTop hε (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (d : ℝ)
    filter_upwards [eventually_ge_atTop d, hd] with N hN hlarge
    let G := Finset.Ico d (N + 1)
    refine ⟨G, (fun i => i - d), (fun i hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2), ?_, ?_, ?_, ?_⟩
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_range.mpr ((Nat.sub_le i d).trans_lt (Finset.mem_Ico.mp hi).2)
    · intro i hi j hj hij
      have hdi := (Finset.mem_Ico.mp hi).1
      have hdj := (Finset.mem_Ico.mp hj).1
      change i - d = j - d at hij
      omega
    · rw [show G.card = N + 1 - d from Nat.card_Ico _ _, Nat.cast_sub (by omega), Nat.cast_succ]
      change (d : ℝ) ≤ ε * (N : ℝ) at hlarge
      nlinarith only [hlarge, hε]
    · intro i hi
      change dist (a i) (a (i - d + d)) ≤ ε
      rw [Nat.sub_add_cancel (Finset.mem_Ico.mp hi).1, dist_self]
      exact hε.le
  have hmatch' : PrefixMatching (fun i => a (i + d)) a := by
    intro ε hε
    have hd := (Tendsto.const_mul_atTop hε (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (d : ℝ)
    filter_upwards [eventually_ge_atTop d, hd] with N hN hlarge
    let G := Finset.range (N + 1 - d)
    refine ⟨G, (fun i => i + d), Finset.range_mono (Nat.sub_le _ _), ?_, ?_, ?_,
      fun _ _ => by simpa using hε.le⟩
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      have h := Finset.mem_range.mp hi
      exact Finset.mem_range.mpr (by omega)
    · intro i _ j _ hij
      change i + d = j + d at hij
      omega
    · rw [show G.card = N + 1 - d from Finset.card_range _, Nat.cast_sub (by omega), Nat.cast_succ]
      change (d : ℝ) ≤ ε * (N : ℝ) at hlarge
      nlinarith only [hlarge, hε]
  exact ⟨empiricalProbability_tendsto_of_prefixMatching hmatch',
    empiricalProbability_tendsto_of_prefixMatching hmatch⟩

end

end CAFrequency
