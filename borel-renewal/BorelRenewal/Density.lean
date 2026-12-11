module

public import BorelRenewal.Frequencies
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

open Filter Set MeasureTheory
open scoped Topology BigOperators

@[expose] public section

namespace BorelRenewal

/-- Number of contacts in the integer interval [a,a+N]. -/
noncomputable def latticeContactCount (z : ℤ → ℝ) (a : ℤ) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range (N + 1)).filter (fun m : ℕ => SupportContact z univ (a + (m : ℤ)))).card

theorem has_bracketing_index {d : ℕ → ℕ} (hd : StrictMono d) (N : ℕ) :
    ∃ i, N < d (i + 1) :=
  ⟨N, (Nat.lt_succ_self N).trans_le hd.le_apply⟩

noncomputable def bracketingIndex (d : ℕ → ℕ) (hd : StrictMono d) (N : ℕ) : ℕ :=
  Nat.find (has_bracketing_index hd N)

theorem bracketingIndex_spec {d : ℕ → ℕ} (hd : StrictMono d) (h0 : d 0 = 0) (N : ℕ) :
    d (bracketingIndex d hd N) ≤ N ∧ N < d (bracketingIndex d hd N + 1) := by
  let j := bracketingIndex d hd N
  have hj : N < d (j + 1) := Nat.find_spec (has_bracketing_index hd N)
  refine ⟨?_, hj⟩
  change d j ≤ N
  by_cases h : j = 0
  · simp [h, h0]
  · have hh := Nat.find_min (has_bracketing_index hd N) (show j - 1 < j by omega)
    have he : j - 1 + 1 = j := by omega
    rw [he] at hh
    omega

theorem bracketingIndex_tendsto {d : ℕ → ℕ} (hd : StrictMono d) :
    Tendsto (bracketingIndex d hd) atTop atTop := by
  apply tendsto_atTop.2
  intro i
  filter_upwards [eventually_ge_atTop (d i)] with N hN
  by_contra h
  have hn : bracketingIndex d hd N + 1 ≤ i := by omega
  have hp : N < d (bracketingIndex d hd N + 1) := Nat.find_spec (has_bracketing_index hd N)
  exact (not_lt_of_ge ((hd.monotone hn).trans hN)) hp

private theorem bracketingIndex_density {d : ℕ → ℕ} (hd : StrictMono d) (h0 : d 0 = 0)
    {μ : ℝ} (hμ : 0 < μ) (h : Tendsto (fun n : ℕ => (d n : ℝ) / (n : ℝ)) atTop (𝓝 μ)) :
    Tendsto (fun N : ℕ => ((bracketingIndex d hd N + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ))
      atTop (𝓝 μ⁻¹) := by
  let j := bracketingIndex d hd
  have hj := bracketingIndex_tendsto hd
  have hj1 : Tendsto (fun n => j n + 1) atTop atTop := (tendsto_add_atTop_nat 1).comp hj
  have hl : Tendsto (fun n : ℕ => (n : ℝ) / (d n : ℝ)) atTop (𝓝 μ⁻¹) := by
    simpa only [inv_div] using h.inv₀ hμ.ne'
  have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hu : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) / (d n : ℝ)) atTop (𝓝 μ⁻¹) := by
    have h' := (tendsto_const_nhds (x := (1 : ℝ))).add hinv |>.div h hμ.ne'
    simp only [add_zero, one_div] at h'
    apply h'.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hdn : (d n : ℝ) ≠ 0 := by
      have hh : n ≤ d n := hd.le_apply
      exact_mod_cast (show d n ≠ 0 by omega)
    change (1 + (n : ℝ)⁻¹) / ((d n : ℝ) / (n : ℝ)) = ((n + 1 : ℕ) : ℝ) / (d n : ℝ)
    push_cast
    field_simp
  have hlo := hl.comp hj1
  have hup := hu.comp hj
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup
  · apply Eventually.of_forall
    intro N
    have hN := (bracketingIndex_spec hd h0 N).2
    change ((j N + 1 : ℕ) : ℝ) / (d (j N + 1) : ℝ) ≤ ((j N + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (by exact_mod_cast Nat.succ_le_of_lt hN)
  · filter_upwards [(tendsto_atTop.1 hj) 1] with N hN
    change 1 ≤ j N at hN
    have hpos : (0 : ℝ) < (d (j N) : ℝ) := by
      have hle : j N ≤ d (j N) := hd.le_apply
      exact_mod_cast (show 0 < d (j N) by omega)
    have hle := (bracketingIndex_spec hd h0 N).1
    change ((j N + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) ≤ ((j N + 1 : ℕ) : ℝ) / (d (j N) : ℝ)
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hpos
      (by exact_mod_cast hle.trans (Nat.le_succ N))

/-- A chain of consecutive contacts enumerates every contact from its first vertex. -/
theorem latticeContactCount_eq_bracketingIndex {z : ℤ → ℝ} {a : ℤ} {C : ℕ → ℤ}
    (h0 : C 0 = a) (hs : ∀ n, NextContact z (C n) (C (n + 1))) :
    ∃ d : ℕ → ℕ, ∃ hd : StrictMono d, d 0 = 0 ∧
      (∀ n, (d n : ℤ) = C n - a) ∧
      ∀ N, latticeContactCount z a N = bracketingIndex d hd N + 1 := by
  classical
  let d (n : ℕ) := (C n - a).toNat
  have hC : StrictMono C := strictMono_nat_of_lt_succ fun i => (hs i).1
  have he (n : ℕ) : (d n : ℤ) = C n - a := by
    have hl := hC.monotone (Nat.zero_le n)
    dsimp [d]
    omega
  have hd : StrictMono d := by
    intro i j hij
    have h' := hC hij
    have hi := he i
    have hj := he j
    omega
  have h0' : d 0 = 0 := by simp [d, h0]
  refine ⟨d, hd, h0', he, fun N => ?_⟩
  let j := bracketingIndex d hd N
  have hbr := bracketingIndex_spec hd h0' N
  have hsets : (Finset.range (N + 1)).filter (fun m : ℕ => SupportContact z univ (a + (m : ℤ))) =
      (Finset.range (j + 1)).image d := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hm, hmc⟩
      let i := bracketingIndex d hd m
      have hp := bracketingIndex_spec hd h0' m
      have hmi : m = d i := by
        have hl : d i ≤ m := hp.1
        have hr : m < d (i + 1) := hp.2
        by_contra hne
        exact (hs i).2.2.2 (a + (m : ℤ)) (by have := he i; omega)
          (by have := he (i + 1); omega) hmc
      have hij : i ≤ j := by
        by_contra hij
        have h' : d (j + 1) ≤ d i := hd.monotone (by omega)
        have hs' : N < d (j + 1) := hbr.2
        omega
      exact ⟨i, by omega, hmi.symm⟩
    · rintro ⟨i, hi, rfl⟩
      have hlt : d i ≤ N := (hd.monotone (by omega : i ≤ j)).trans hbr.1
      have ht : a + (d i : ℤ) = C i := by have := he i; omega
      rw [ht]
      exact ⟨by omega, (hs i).2.1⟩
  unfold latticeContactCount
  rw [hsets, Finset.card_image_of_injective _ hd.injective, Finset.card_range]

theorem palm_lattice_contact_density {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (a : ℤ) :
    ∀ᵐ E ∂palmMeasure δ a, Tendsto
      (fun N : ℕ => (latticeContactCount (bilateralPath δ E) a N : ℝ) / ((N + 1 : ℕ) : ℝ))
      atTop (𝓝 (1 - δ)) := by
  filter_upwards [palm_contact_growth hδ hδ' a, palmMeasure_ae_consecutive hδ' a] with E hE hs
  let z := bilateralPath δ E
  let C (n : ℕ) := contactAt z a n
  have h0 : C 0 = a := by simp [C]
  have hstep (n : ℕ) : NextContact z (C n) (C (n + 1)) := by
    simpa only [C, Nat.cast_add, Nat.cast_one] using hs (n : ℤ)
  obtain ⟨d, hd, h0', he, hcnt⟩ := latticeContactCount_eq_bracketingIndex h0 hstep
  have hlim : Tendsto (fun n : ℕ => (d n : ℝ) / (n : ℝ)) atTop (𝓝 (1 / (1 - δ))) := by
    have he' (n : ℕ) : (d n : ℝ) =
        ((contactAt (bilateralPath δ E) a (n : ℤ) - a : ℤ) : ℝ) := by
      exact_mod_cast he n
    simp_rw [he']
    exact hE
  change Tendsto (fun N : ℕ => (latticeContactCount z a N : ℝ) / ((N + 1 : ℕ) : ℝ)) _ _
  simp_rw [hcnt]
  simpa only [one_div, inv_inv] using
    bracketingIndex_density hd h0' (one_div_pos.mpr (sub_pos.mpr hδ')) hlim

theorem ae_lattice_contact_density_at_contacts {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∀ᵐ E ∂bilateralExp, ∀ a, E ∈ globalContactEvent δ a → Tendsto
      (fun N : ℕ => (latticeContactCount (bilateralPath δ E) a N : ℝ) / ((N + 1 : ℕ) : ℝ))
      atTop (𝓝 (1 - δ)) :=
  ae_for_all_contacts_of_palm (fun a => palm_lattice_contact_density hδ hδ' a)

open Classical in
private theorem latticeContactCount_as_sum (z : ℤ → ℝ) (a : ℤ) (N : ℕ) :
    latticeContactCount z a N =
      ∑ i ∈ Finset.range (N + 1), if SupportContact z univ (a + (i : ℤ)) then 1 else 0 := by
  unfold latticeContactCount
  exact (Finset.sum_boole (R := ℕ) (fun i : ℕ => SupportContact z univ (a + (i : ℤ))) (Finset.range (N + 1))).symm

/-- Changing the fixed lattice origin changes the contact count by a finite shift and a constant. -/
theorem lattice_density_shift {z : ℤ → ℝ} {a b : ℤ} {p : ℝ} (hab : a ≤ b)
    (h : Tendsto (fun N : ℕ => (latticeContactCount z a N : ℝ) / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 p)) :
    Tendsto (fun N : ℕ => (latticeContactCount z b N : ℝ) / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 p) := by
  classical
  let d := (b - a).toNat
  have hd : a + (d : ℤ) = b := by dsimp [d]; omega
  let K : ℕ := ∑ i ∈ Finset.range d, if SupportContact z univ (a + (i : ℤ)) then 1 else 0
  have hcnt (N : ℕ) : latticeContactCount z a (N + d) = K + latticeContactCount z b N := by
    rw [latticeContactCount_as_sum, latticeContactCount_as_sum,
      show N + d + 1 = d + (N + 1) by omega, Finset.sum_range_add]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have he : a + ((d + i : ℕ) : ℤ) = b + (i : ℤ) := by omega
    rw [he]
  have ho : Tendsto (fun N : ℕ => (((N + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).comp (tendsto_add_atTop_nat 1)
  have hr : Tendsto (fun N : ℕ => ((N + d + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have he := (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := (d : ℝ))).mul ho)
    simp only [mul_zero, add_zero] at he
    apply he.congr
    intro N
    have hn : (((N + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
    field_simp
    push_cast
    ring
  have hshift := h.comp (tendsto_add_atTop_nat d)
  have hk := (tendsto_const_nhds (x := (K : ℝ))).mul ho
  have hlim := (hshift.mul hr).sub hk
  simp only [mul_one, mul_zero, sub_zero] at hlim
  apply hlim.congr
  intro N
  change (latticeContactCount z a (N + d) : ℝ) / ((N + d + 1 : ℕ) : ℝ) *
      (((N + d + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ)) - (K : ℝ) * (((N + 1 : ℕ) : ℝ))⁻¹ =
    (latticeContactCount z b N : ℝ) / ((N + 1 : ℕ) : ℝ)
  rw [hcnt, Nat.cast_add]
  have hN : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hD : ((N + d + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- Almost-sure lattice contact density in the unconditioned bilateral model. -/
theorem ae_lattice_contact_density {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∀ᵐ E ∂bilateralExp, ∀ b : ℤ, Tendsto
      (fun N : ℕ => (latticeContactCount (bilateralPath δ E) b N : ℝ) / ((N + 1 : ℕ) : ℝ))
      atTop (𝓝 (1 - δ)) := by
  filter_upwards [ae_lattice_contact_density_at_contacts hδ hδ',
    bilateralPath_ae_coercive hδ', bilateralPath_ae_noCollinear δ] with E hE hc ht
  intro b
  obtain ⟨a, ha, hca⟩ := (contacts_unbounded hc ht b).1
  exact lattice_density_shift ha (hE a hca)

end BorelRenewal
