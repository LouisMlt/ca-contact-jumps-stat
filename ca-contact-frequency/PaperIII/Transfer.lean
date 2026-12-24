module

public import PaperIII.Faces
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Deterministic counting in Paper III Theorem 6. -/
open CAFrequency Filter
open scoped Topology
@[expose] public section
namespace PaperIII
noncomputable section

private theorem adjacent_faces {x y : ℕ → ℝ} (hx : StrictMono x)
    (hC : ∀ N, ∃ i ≥ N, contact x y i) {i : ℕ} (hi : contact x y i) :
    ∃ u v, AdjacentContacts x y u i ∧ AdjacentContacts x y i v := by
  classical
  let S := (Finset.range i).filter (IsContact x y)
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hi.1, isContact_zero_of_isContact hx hi.2⟩⟩
  let u := S.max' hS
  have hu := Finset.mem_filter.mp (S.max'_mem hS)
  have hex : ∃ v, i < v ∧ IsContact x y v := by
    obtain ⟨v,hv,hcv⟩ := hC (i+1)
    exact ⟨v,hv,hcv.2⟩
  let v := Nat.find hex
  have hv := Nat.find_spec hex
  refine ⟨u,v,⟨Finset.mem_range.mp hu.1, hu.2, hi.2, ?_⟩, ⟨hv.1, hi.2, hv.2, ?_⟩⟩
  · intro j hj hji hc
    exact (not_le_of_gt hj) (S.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hji, hc⟩))
  · intro j hj hjv hc
    exact (not_le_of_gt hjv) (Nat.find_min' hex ⟨hj,hc⟩)

def longLeft (x y : ℕ → ℝ) (M i : ℕ) : Prop :=
  ∃ u, AdjacentContacts x y u i ∧ M < i - u

def longRight (x y : ℕ → ℝ) (M i : ℕ) : Prop :=
  ∃ v, AdjacentContacts x y i v ∧ M < v - i

/-- The arithmetic input to the deterministic transfer concerns the two
actual faces, with both lengths bounded by M and the actual margin at most η. -/
def shortSmall (x y : ℕ → ℝ) (M : ℕ) (η : ℝ) (i : ℕ) : Prop :=
  ∃ u v, AdjacentContacts x y u i ∧ AdjacentContacts x y i v ∧
    i - u ≤ M ∧ v - i ≤ M ∧ margin x y i ≤ η

private theorem separated_count {p : ℕ → Prop} {M : ℕ}
    (hp : ∀ i j, p i → p j → i < j → i + M ≤ j) (N : ℕ) :
    prefixCount p N * M ≤ N + M := by
  classical
  let S := (Finset.range N).filter p
  let F := S ×ˢ Finset.range M
  have hcard := Finset.card_le_card_of_injOn (s := F) (t := Finset.range (N+M))
    (fun ij => ij.1 + ij.2) (by
      intro ij hij
      have h := Finset.mem_product.mp hij
      have h1 := Finset.mem_range.mp (Finset.mem_filter.mp h.1).1
      have h2 := Finset.mem_range.mp h.2
      exact Finset.mem_range.mpr (by dsimp; omega)) (by
      rintro ⟨i,k⟩ hi ⟨j,l⟩ hj heq
      have hi' := Finset.mem_product.mp hi
      have hj' := Finset.mem_product.mp hj
      have hpi := (Finset.mem_filter.mp hi'.1).2
      have hpj := (Finset.mem_filter.mp hj'.1).2
      have hk := Finset.mem_range.mp hi'.2
      have hl := Finset.mem_range.mp hj'.2
      change i+k = j+l at heq
      have he : i = j := by
        rcases lt_trichotomy i j with hij | hij | hij
        · have := hp i j hpi hpj hij; omega
        · exact hij
        · have := hp j i hpj hpi hij; omega
      subst j
      congr
      omega)
  simpa [F, S, prefixCount] using hcard

private theorem separated_mean {p : ℕ → Prop} {M : ℕ} (hM : 0 < M)
    (hp : ∀ i j, p i → p j → i < j → i + M ≤ j) :
    ∀ᶠ N in atTop, prefixMean (indicator p) N ≤ 2 / (M : ℝ) := by
  filter_upwards [eventually_ge_atTop M] with N hN
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hM.trans_le hN
  have hcount : (prefixCount p N : ℝ) * M ≤ N + M := by exact_mod_cast separated_count hp N
  have hNM : (M : ℝ) ≤ N := by exact_mod_cast hN
  rw [prefixMean_indicator_eq, div_le_div_iff₀ hN0 hM0]
  linarith

/-- The deterministic implication of §7 given control of the small-margin
roots on short actual faces. Applications must still derive this control
from the slope expansion, window alignment and the sieve. -/
theorem density_zero_of_short_faces {x y : ℕ → ℝ} (hx : StrictMono x)
    (hm : Tendsto (prefixMean (margin x y)) atTop (𝓝 0))
    (hshort : ∀ (M : ℕ), 0 < M → ∀ ε : ℝ, 0 < ε →
      ∃ η : ℝ, 0 < η ∧ ∀ᶠ N in atTop, prefixMean (indicator (shortSmall x y M η)) N < ε) :
    Tendsto (density x y) atTop (𝓝 0) := by
  apply density_zero_of_cofinal_case
  intro hc
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (16 / ε)
  have hMp : 0 < M := by
    exact_mod_cast (show (0 : ℝ) < M from (div_pos (by norm_num) hε).trans hM)
  have hbound : 2 / (M : ℝ) < ε / 8 := by
    rw [div_lt_iff₀ (show (0 : ℝ) < M by exact_mod_cast hMp)]
    have := (div_lt_iff₀ hε).mp hM
    nlinarith
  obtain ⟨η, hη, hS⟩ := hshort M hMp (ε/4) (by positivity)
  have hL : ∀ i j, longLeft x y M i → longLeft x y M j → i < j → i + M ≤ j := by
    rintro i j ⟨_,hi,_⟩ ⟨v,hj,hv⟩ hij
    have h : i ≤ v := le_of_not_gt fun hlt => hj.2.2.2 i hlt hij hi.2.2.1
    omega
  have hR : ∀ i j, longRight x y M i → longRight x y M j → i < j → i + M ≤ j := by
    rintro i j ⟨u,hi,hu⟩ ⟨_,hj,_⟩ hij
    have h : u ≤ j := le_of_not_gt fun hlt => hi.2.2.2 j hij hlt hj.2.1
    omega
  let L := indicator (longLeft x y M)
  let R := indicator (longRight x y M)
  let B := indicator (fun i => η < margin x y i)
  let S := indicator (shortSmall x y M η)
  have hcover (i : ℕ) : indicator (contact x y) i ≤ L i + R i + B i + S i := by
    classical
    by_cases hi : contact x y i
    · obtain ⟨u,v,hu,hv⟩ := adjacent_faces hx hc hi
      have hh : longLeft x y M i ∨ longRight x y M i ∨ η < margin x y i ∨ shortSmall x y M η i := by
        by_cases hl : M < i-u
        · exact Or.inl ⟨u,hu,hl⟩
        by_cases hr : M < v-i
        · exact Or.inr (Or.inl ⟨v,hv,hr⟩)
        by_cases hb : η < margin x y i
        · exact Or.inr (Or.inr (Or.inl hb))
        exact Or.inr (Or.inr (Or.inr ⟨u,v,hu,hv,by omega,by omega,le_of_not_gt hb⟩))
      have h0 := indicator_nonneg (longLeft x y M) i
      have h1 := indicator_nonneg (longRight x y M) i
      have h2 := indicator_nonneg (fun j => η < margin x y j) i
      have h3 := indicator_nonneg (shortSmall x y M η) i
      rcases hh with hh | hh | hh | hh
      · have : L i = 1 := by simp [L,indicator,hh]
        simp only [indicator, hi, ite_true]
        change 1 ≤ L i + R i + B i + S i
        dsimp only [R,B,S]
        linarith
      · have : R i = 1 := by simp [R,indicator,hh]
        simp only [indicator, hi, ite_true]
        change 1 ≤ L i + R i + B i + S i
        dsimp only [L,B,S]
        linarith
      · have : B i = 1 := by simp [B,indicator,hh]
        simp only [indicator, hi, ite_true]
        change 1 ≤ L i + R i + B i + S i
        dsimp only [L,R,S]
        linarith
      · have : S i = 1 := by simp [S,indicator,hh]
        simp only [indicator, hi, ite_true]
        change 1 ≤ L i + R i + B i + S i
        dsimp only [L,R,B]
        linarith
    · simpa only [indicator, hi, ite_false] using
        (show 0 ≤ L i + R i + B i + S i by
          exact add_nonneg (add_nonneg (add_nonneg (indicator_nonneg ..)
            (indicator_nonneg ..)) (indicator_nonneg ..)) (indicator_nonneg ..))
  filter_upwards [separated_mean hMp hL, separated_mean hMp hR, hS,
    (large_margin_density_zero hη hm).eventually (Iio_mem_nhds (show (0 : ℝ) < ε/4 by positivity))]
    with N hnL hnR hnS hnB
  have h := prefixMean_mono hcover N
  simp only [prefixMean_add] at h
  have h0 : 0 ≤ density x y N := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ => indicator_nonneg _ i)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  change prefixMean L N ≤ _ at hnL
  change prefixMean R N ≤ _ at hnR
  change prefixMean S N < _ at hnS
  change prefixMean B N < _ at hnB
  exact h.trans_lt (by linarith)

end
end PaperIII
