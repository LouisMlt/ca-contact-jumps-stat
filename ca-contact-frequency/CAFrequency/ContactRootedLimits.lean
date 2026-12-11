module

public import CAFrequency.ContactSaturation
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section

open Filter
open scoped BigOperators Topology

namespace CAFrequency

noncomputable section

private theorem sum_sites_eq_sum_contacts {c : ℕ → ℕ} (hc : StrictMono c) {p q : ℕ → Prop}
    (hp : ∀ i, p i ↔ ∃ j, c j = i) (hq : ∀ i, q i → p i) (J : ℕ) :
    (∑ i ∈ Finset.range (c J), indicator q i) = ∑ j ∈ Finset.range J, indicator q (c j) := by
  classical
  let F := (Finset.range J).image c
  have hF : F ⊆ Finset.range (c J) := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_range.mpr (hc (Finset.mem_range.mp hj))
  have hsum : (∑ i ∈ Finset.range (c J), indicator q i) = ∑ i ∈ F, indicator q i := by
    refine (Finset.sum_subset hF ?_).symm
    intro i hi hiF
    have hn : ¬ q i := by
      intro hqi
      obtain ⟨j, rfl⟩ := (hp i).mp (hq i hqi)
      exact hiF (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr
        (hc.lt_iff_lt.mp (Finset.mem_range.mp hi)), rfl⟩)
    simp [indicator, hn]
  rw [hsum, Finset.sum_image (fun _ _ _ _ h => hc.injective h)]

theorem contact_density_at_contact {c : ℕ → ℕ} (hc : StrictMono c) {p : ℕ → Prop}
    (hp : ∀ i, p i ↔ ∃ j, c j = i) (J : ℕ) :
    prefixMean (indicator p) (c J) = (J : ℝ) / (c J : ℝ) := by
  classical
  rw [prefixMean, sum_sites_eq_sum_contacts hc hp (fun _ h => h), div_eq_mul_inv, mul_comm]
  have h (j : ℕ) : p (c j) := (hp (c j)).mpr ⟨j, rfl⟩
  simp [indicator, h]

/-- A word that starts at a contact has Palm empirical frequency given
by its site frequency divided by the contact density. -/
theorem contact_rooted_frequency_of_site_frequency {c : ℕ → ℕ} (hc : StrictMono c)
    {p q : ℕ → Prop} (hp : ∀ i, p i ↔ ∃ j, c j = i) (hq : ∀ i, q i → p i)
    {α β : ℝ} (hα : 0 < α) (hD : Tendsto (prefixMean (indicator p)) atTop (𝓝 α))
    (hQ : Tendsto (prefixMean (indicator q)) atTop (𝓝 β)) :
    Tendsto (prefixMean (indicator (fun j => q (c j)))) atTop (𝓝 (β / α)) := by
  have h := (hQ.comp hc.tendsto_atTop).div (hD.comp hc.tendsto_atTop) hα.ne'
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with J hJ
  have hJ0 : (J : ℝ) ≠ 0 := by exact_mod_cast (show J ≠ 0 by omega)
  have hc0 : (c J : ℝ) ≠ 0 := by
    exact_mod_cast (show c J ≠ 0 from (Nat.zero_le (c 0)).trans_lt (hc (by omega)) |>.ne')
  change prefixMean (indicator q) (c J) / prefixMean (indicator p) (c J) = _
  rw [contact_density_at_contact hc hp]
  unfold prefixMean
  rw [sum_sites_eq_sum_contacts hc hp hq]
  field_simp [hc0, hJ0]
  exact Finset.sum_congr rfl fun _ _ => by simp [indicator]

theorem mean_contactSpacing_of_density {c : ℕ → ℕ} (hc : StrictMono c)
    {p : ℕ → Prop} (hp : ∀ i, p i ↔ ∃ j, c j = i) {α : ℝ} (hα : 0 < α)
    (hD : Tendsto (prefixMean (indicator p)) atTop (𝓝 α)) :
    Tendsto (prefixMean (fun j => ((c (j + 1) - c j : ℕ) : ℝ))) atTop (𝓝 (1 / α)) := by
  have h := ((hD.comp hc.tendsto_atTop).inv₀ hα.ne').sub
    ((tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul (c 0 : ℝ))
  simp only [mul_zero, sub_zero, ← one_div] at h
  refine h.congr (fun J => ?_)
  simp only [Function.comp_apply, contact_density_at_contact hc hp]
  have hsum : (∑ j ∈ Finset.range J, ((c (j + 1) - c j : ℕ) : ℝ)) = (c J : ℝ) - c 0 := by
    induction J with
    | zero => simp
    | succ J ih =>
      rw [Finset.sum_range_succ, ih, Nat.cast_sub (hc.monotone (Nat.le_succ J))]
      ring
  rw [one_div, inv_div, prefixMean, hsum]
  simp only [div_eq_mul_inv, one_mul]
  ring

end

end CAFrequency
