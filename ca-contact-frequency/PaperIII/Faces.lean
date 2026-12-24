module

public import PaperIII.Margins
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The two actual adjacent faces in Paper III §7. -/
open CAFrequency Filter
open scoped Topology
@[expose] public section
namespace PaperIII
noncomputable section

/-- Zero-margin contacts, including collinear vertices, satisfy this identity. -/
theorem margin_eq_adjacent_chords {x y : ℕ → ℝ} (hx : StrictMono x) (hy : StrictMono y)
    {u i v : ℕ} (hL : AdjacentContacts x y u i) (hR : AdjacentContacts x y i v) :
    margin x y i = ((i : ℝ) + 1) *
      (Real.log (secant x y u i) - Real.log (secant x y i v)) := by
  rw [margin_eq_of_contact hx hy ⟨Nat.zero_lt_of_lt hL.1, hR.2.1⟩,
    leftSecantInf_eq_of_supporting_chord hx hL.1
      (chord_supports_at_right hx hL.1 (adjacent_chord_supports hx hL)),
    rightSecantSup_eq_of_supporting_chord hx hR.1 (adjacent_chord_supports hx hR)]

/-- A positive threshold on the normalized margin costs a vanishing fraction
of roots when its mean vanishes. -/
theorem large_margin_density_zero {x y : ℕ → ℝ} {η : ℝ} (hη : 0 < η)
    (hmean : Tendsto (prefixMean (margin x y)) atTop (𝓝 0)) :
    Tendsto (prefixMean (indicator (fun i => η < margin x y i))) atTop (𝓝 0) := by
  have h (i : ℕ) : indicator (fun i => η < margin x y i) i ≤ margin x y i / η := by
    classical
    unfold indicator
    split
    · exact (le_div_iff₀ hη).mpr (by simpa using le_of_lt ‹η < margin x y i›)
    · exact div_nonneg (margin_nonneg x y i) hη.le
  refine tendsto_const_nhds.squeeze (by
    simpa only [zero_div, ← prefixMean_div_const] using hmean.div_const η) ?_ ?_
  · intro N
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => indicator_nonneg _ i)
  · intro N
    exact prefixMean_mono h N


theorem prefixMean_indicator_eq (p : ℕ → Prop) (N : ℕ) :
    prefixMean (indicator p) N = (prefixCount p N : ℝ) / N := by
  rw [div_eq_mul_inv, mul_comm, prefixCount_eq_mass]
  simp [intervalMass, prefixMean, Nat.Ico_zero_eq_range]

/-- The finite-contact case of Theorem 6. The argument works for any predicate
whose true indices all lie in a fixed prefix. -/
theorem density_zero_of_bounded {p : ℕ → Prop} {B : ℕ} (hB : ∀ i, p i → i < B) :
    Tendsto (prefixMean (indicator p)) atTop (𝓝 0) := by
  have hcount (N : ℕ) : prefixCount p N ≤ B := by
    classical
    unfold prefixCount
    rw [← Finset.card_range B]
    apply Finset.card_le_card
    intro i hi
    exact Finset.mem_range.mpr (hB i (Finset.mem_filter.mp hi).2)
  have ht := tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ)) (a := (B : ℝ))
  apply tendsto_const_nhds.squeeze ht
  · intro N
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => indicator_nonneg _ i)
  · intro N
    rw [prefixMean_indicator_eq]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hcount N)) (by positivity)

/-- A sparse cofinal case suffices for an unrestricted density theorem. -/
theorem density_zero_of_cofinal_case {x y : ℕ → ℝ}
    (h : (∀ N, ∃ i ≥ N, contact x y i) → Tendsto (density x y) atTop (𝓝 0)) :
    Tendsto (density x y) atTop (𝓝 0) := by
  by_cases hc : ∀ N, ∃ i ≥ N, contact x y i
  · exact h hc
  · push Not at hc
    obtain ⟨B,hB⟩ := hc
    exact density_zero_of_bounded (B := B) fun i hi => lt_of_not_ge fun hge => hB i hge hi

end
end PaperIII
