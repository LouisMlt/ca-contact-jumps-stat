module

public import CAFrequency.EmpiricalTransfer
public import Mathlib.Algebra.Order.Floor.Semifield

@[expose] public section

open Filter
open scoped Topology

namespace CAFrequency

/-- Match two full prefixes on all good roots, truncating only the
vanishing boundary portion where a comparison index exceeds the cutoff. -/
theorem prefixMatching_of_good_roots {Ω : Type*} [PseudoMetricSpace Ω] {a b : ℕ → Ω}
    (p : ℕ → ℕ) (good : ℕ → Prop)
    (hinj : Set.InjOn p {i | good i})
    (hcount : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
      ∃ G : Finset ℕ, G ⊆ Finset.range N ∧ (∀ i ∈ G, good i) ∧
        (N : ℝ) - (G.card : ℝ) ≤ ε * (N : ℝ))
    (hrank : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, good i → (p i : ℝ) ≤ (1 + η) * (i : ℝ))
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, good i → dist (a i) (b (p i)) ≤ ε) :
    PrefixMatching a b := by
  classical
  intro ε hε
  let η := ε / 4
  have hη : 0 < η := by dsimp [η]; positivity
  have hv : 0 < 1 + η := by positivity
  obtain ⟨A, hA⟩ := eventually_atTop.1 ((hrank η hη).and (hclose ε hε))
  have hs : Tendsto (fun n : ℕ => n + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_succ n) tendsto_id
  have hgrow : ∀ᶠ n : ℕ in atTop, (A : ℝ) + 1 ≤ η * ((n + 1 : ℕ) : ℝ) :=
    (Tendsto.const_mul_atTop hη (tendsto_natCast_atTop_atTop.comp hs)).eventually_ge_atTop _
  filter_upwards [hs.eventually (hcount η hη), hgrow] with N hN hlarge
  let M := N + 1
  obtain ⟨G, hG, hgood, hcard⟩ := hN
  let U := ⌊(M : ℝ) / (1 + η)⌋₊
  let H := G ∩ Finset.Ico A U
  have hU : (U : ℝ) ≤ (M : ℝ) / (1 + η) := Nat.floor_le (by positivity)
  have hM0 : 0 ≤ (M : ℝ) := Nat.cast_nonneg _
  have hUM : U ≤ M := by
    have h : (U : ℝ) ≤ (M : ℝ) := hU.trans ((div_le_iff₀ hv).mpr (by
      nlinarith only [mul_nonneg hM0 hη.le]))
    exact_mod_cast h
  have hMU : (M : ℝ) - U ≤ η * (M : ℝ) + 1 := by
    have hh := Nat.lt_floor_add_one ((M : ℝ) / (1 + η))
    have hl : (M : ℝ) - η * (M : ℝ) ≤ (M : ℝ) / (1 + η) :=
      (le_div_iff₀ hv).mpr (by nlinarith only [mul_nonneg (sq_nonneg η) hM0])
    change (M : ℝ) / (1 + η) < (U : ℝ) + 1 at hh
    linarith only [hh, hl]
  have hH' : H ⊆ G := Finset.inter_subset_left
  have hH : H ⊆ Finset.range M := hH'.trans hG
  have hgood' (i : ℕ) (hi : i ∈ H) : good i := hgood i (Finset.mem_inter.mp hi).1
  refine ⟨H, p, hH, ?_, fun i hi j hj hij => hinj (hgood' i hi) (hgood' j hj) hij, ?_, ?_⟩
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    have hi' := Finset.mem_Ico.mp (Finset.mem_inter.mp hi).2
    apply Finset.mem_range.mpr
    have hlt : (p i : ℝ) < M := calc
      _ ≤ (1 + η) * i := (hA i hi'.1).1 (hgood' i hi)
      _ < (1 + η) * U := mul_lt_mul_of_pos_left (by exact_mod_cast hi'.2) hv
      _ ≤ (M : ℝ) := by simpa only [mul_comm (1 + η)] using (le_div_iff₀ hv).mp hU
    exact_mod_cast hlt
  · have hsmall : (G \ H).card ≤ A + (M - U) := by
      refine (Finset.card_le_card (t := Finset.range A ∪ Finset.Ico U M) ?_).trans ?_
      · intro i hi
        obtain ⟨hiG, hiH⟩ := Finset.mem_sdiff.mp hi
        have hiM := Finset.mem_range.mp (hG hiG)
        by_cases hiA : i < A
        · exact Finset.mem_union_left _ (Finset.mem_range.mpr hiA)
        · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨
            le_of_not_gt (fun h => hiH (Finset.mem_inter.mpr ⟨hiG, Finset.mem_Ico.mpr ⟨le_of_not_gt hiA, h⟩⟩)),
            hiM⟩)
      · simpa only [Finset.card_range, Nat.card_Ico] using Finset.card_union_le (Finset.range A) (Finset.Ico U M)
    rw [Finset.card_sdiff_of_subset hH'] at hsmall
    have hsmallR : (G.card : ℝ) - H.card ≤ (A : ℝ) + ((M : ℝ) - U) := by
      have h : ((G.card - H.card : ℕ) : ℝ) ≤ ((A + (M - U) : ℕ) : ℝ) := by exact_mod_cast hsmall
      rwa [Nat.cast_sub (Finset.card_le_card hH'), Nat.cast_add, Nat.cast_sub hUM] at h
    rw [← Nat.cast_succ]
    change (M : ℝ) - (H.card : ℝ) ≤ ε * (M : ℝ)
    change (A : ℝ) + 1 ≤ η * (M : ℝ) at hlarge
    change (M : ℝ) - (G.card : ℝ) ≤ η * (M : ℝ) at hcard
    have hpos : 0 ≤ ε * (M : ℝ) := mul_nonneg hε.le (Nat.cast_nonneg _)
    dsimp [η] at hlarge hcard hMU
    linarith only [hlarge, hcard, hMU, hsmallR, hpos]
  · intro i hi
    exact (hA i (Finset.mem_Ico.mp (Finset.mem_inter.mp hi).2).1).2 (hgood' i hi)

end CAFrequency
