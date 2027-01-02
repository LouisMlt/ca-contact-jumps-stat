module

public import CAFrequency.FittedAsymptotics
public import CAFrequency.SlopeIdentity

@[expose] public section

open Filter FixedLevelFaithful
open scoped BigOperators Topology

namespace CAFrequency

noncomputable section

theorem caY_strictMono {a : ℕ → ℕ} (ha : CATailEnumeration a) {k : ℕ} (hk : 0 < k) :
    StrictMono (caY k a) := by
  obtain ⟨z, hz⟩ := ca_threshold_coordinates_exist ha
  apply strictMono_nat_of_lt_succ
  intro i
  have hi : 0 < a i := by have := (tail_state_allowed ha i).2; omega
  have hj : 0 < a (i + 1) := hi.trans (ha.strictMono (Nat.lt_succ_self i))
  have hlog := Real.log_lt_log (by exact_mod_cast hi)
    (by exact_mod_cast ha.strictMono (Nat.lt_succ_self i) : (a i : ℝ) < a (i + 1))
  have hpos := mul_pos (firstCritical_pos (hz.2.1 i)) (sub_pos.mpr hlog)
  rw [← ca_threshold_log_increment hz i] at hpos
  have hρ := (Real.log_lt_log_iff (rho_pos hi) (rho_pos hj)).mp (sub_pos.mp hpos)
  exact pow_lt_pow_left₀ hρ (rho_pos hi).le hk.ne'

/-- Include the reference as the initial geometric contact. The frequency
enumeration `c` continues to exclude it. -/
def caHullContacts (c : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => c j

theorem caHullContacts_strictMono {a c : ℕ → ℕ} {k : ℕ} {α : ℝ}
    (ha : CATailEnumeration a) (hc : CAContactIndices k α a c) :
    StrictMono (caHullContacts c) := by
  apply strictMono_nat_of_lt_succ
  intro j
  cases j with
  | zero => exact ca_contact_index_pos ha hc 0
  | succ j => exact hc.strictMono (Nat.lt_succ_self j)

theorem ca_adjacentHullContacts {a c : ℕ → ℕ} {k : ℕ} {α : ℝ} (hα : 0 < α)
    (ha : CATailEnumeration a) (hc : CAContactIndices k α a c) (j : ℕ) :
    AdjacentContacts (caX α a) (caY k a) (caHullContacts c j) (caHullContacts c (j + 1)) := by
  cases j with
  | succ j => exact ca_adjacentContacts ha hc j
  | zero =>
      have hfirst := (ca_adjacentContacts ha hc 0).2.1
      refine ⟨ca_contact_index_pos ha hc 0,
        isContact_zero_of_isContact (caX_strictMono ha hα) hfirst, hfirst, ?_⟩
      intro i hi hbefore hcontact
      obtain ⟨j, hj⟩ := (hc.complete i).mp ((support_contact_equivalence ha hi).mp hcontact)
      exact (not_lt_of_ge ((hc.strictMono.monotone (Nat.zero_le j)).trans_eq hj)) hbefore

/-- Conservation on the actual CA tail, given the full-sequence elementary
log-slope asymptotic. The reference weighs zero. -/
theorem ca_supporting_margin_conservation_of_slope_profile {a c : ℕ → ℕ} {k : ℕ} {α C : ℝ}
    (hk : 0 < k) (hα : 0 < α) (ha : CATailEnumeration a) (hc : CAContactIndices k α a c)
    (hs : Tendsto (fun i => Real.log (caSlope k α a i) -
      logarithmicSlopeProfile α ((k : ℝ) - 1 - α) C i) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ *
      ∑ i ∈ Finset.range N, supportingMargin (caX α a) (caY k a) (i + 1))
      atTop (𝓝 α) :=
  tendsto_supportingMargin_mean_of_elementary_profile (caX_strictMono ha hα)
    (caY_strictMono ha hk) (caHullContacts_strictMono ha hc) rfl (ca_adjacentHullContacts hα ha hc) hα hs

end

end CAFrequency
