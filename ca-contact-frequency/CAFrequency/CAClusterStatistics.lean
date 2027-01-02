module

public import CAFrequency.CAClusterTransfer
public import CAFrequency.CAQuantitativeDensity

@[expose] public section

open Filter FixedLevelFaithful Set
open scoped BigOperators Topology

namespace CAFrequency

noncomputable section

/-- Clean two-prime windows give a positive lower frequency of skipped states. -/
theorem ca_positive_noncontact_frequency_of_mastrostefano {a : ℕ → ℕ} {z : ℕ → ℝ}
    {k : ℕ} {α γ : ℝ} (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hk : 1 ≤ k) (hα : 0 < α) (hα' : α < 1)
    (hmastro : MastrostefanoInput) : PositiveLowerFrequency (fun i => ¬Contact k α (a (i + 1))) := by
  obtain ⟨P, hP⟩ := fresh_ca_abscissa_size ha
  obtain ⟨w, hw, hwin⟩ := hmastro 2
  let V := 2 * (7 : ℝ) * ((k : ℝ) + 1)
  have hV : 0 < V := by dsimp [V]; positivity
  let radius := min (w / 2) ((1 - α) / V)
  have hwidth : 0 < radius := lt_min (by positivity) (div_pos (sub_pos.mpr hα') hV)
  have hwidthw : radius < w := (min_le_left _ _).trans_lt (by linarith)
  have hwidthbound : V * radius ≤ 1 - α := by
    simpa only [mul_comm] using (le_div_iff₀ hV).mp (min_le_right (w / 2) ((1 - α) / V))
  obtain ⟨P₀, hcount⟩ := cleanWindowAccounting_of_threshold_scales ha hz hsc
    (by decide : 0 < 2) P hwidth
  have hstart := positiveFrequency_remove_negligible (hwin radius hwidth hwidthw)
    (spoiled_log_window_starts_negligible (max P P₀) hwidth.le)
  have hclean := positiveFrequency_of_windowAnchorCounting
    (positiveFrequency_mono (fun _ h => ⟨h.1, not_not.mp h.2⟩) hstart) hcount
  apply positiveFrequency_mono _ hclean
  intro i hi hcontact
  obtain ⟨p, hp, hprime, hcut, hfresh, hstep, hclose⟩ := hi
  let u := p 0
  let v := p 1
  have hpu : Nat.Prime u := hprime 0
  have hpv : Nat.Prime v := hprime 1
  have hpv' : u < v := hp (by decide : (0 : Fin 2) < 1)
  have hstepu : a (i + 1) = a i * u := by simpa [u] using hstep 0
  have hstepv : a (i + 1 + 1) = a (i + 1) * v := by
    simpa [v, Nat.add_assoc] using hstep 1
  obtain ⟨hlogu, hsize⟩ := hP i u (hcut 0) hpu (hfresh 0)
  have hgap : (v : ℝ) - u ≤ radius * Real.log (u : ℝ) := hclose 0 1 rfl
  have hsl := ca_slope_rises_across_narrow_fresh_pair ha hk hα hα' hpu hpv hpv'
    (hfresh 0) (hfresh 1) hstepu hstepv hlogu (by norm_num : (0 : ℝ) < 7)
    (mul_nonneg hwidth.le (by linarith)) hgap hsize (by
      change V * (radius * Real.log (u : ℝ)) ≤ _
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hwidthbound (by linarith))
  exact not_contact_of_increasing_slopes (caX_strictMono ha hα) hsl
    ((support_contact_equivalence ha (Nat.succ_pos i)).mpr hcontact)

theorem ca_contact_density_upper_strict {a : ℕ → ℕ} {z : ℕ → ℝ}
    {k : ℕ} {α γ : ℝ} (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hk : 1 ≤ k) (hα : 0 < α) (hα' : α < 1)
    (hmastro : MastrostefanoInput) :
    ∃ d : ℝ, 0 < d ∧ limsup (prefixMean (indicator (fun i => Contact k α (a (i + 1))))) atTop ≤ 1 - d := by
  let p (i : ℕ) := Contact k α (a (i + 1))
  obtain ⟨d, hd, hn⟩ := ca_positive_noncontact_frequency_of_mastrostefano ha hz hsc hk hα hα' hmastro
  refine ⟨d, hd, limsup_le_of_le
    (isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall (prefixMean_indicator_nonneg p))) ?_⟩
  filter_upwards [hn, eventually_ge_atTop (1 : ℕ)] with N hN hN1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  rw [prefixCount_eq_mass, intervalMass, Nat.Ico_zero_eq_range] at hN
  have hsum : (∑ i ∈ Finset.range N, indicator p i) +
      (∑ i ∈ Finset.range N, indicator (fun i => ¬p i) i) = (N : ℝ) := by
    rw [← Finset.sum_add_distrib]
    calc
      _ = ∑ _ ∈ Finset.range N, (1 : ℝ) := Finset.sum_congr rfl fun i _ => by
        by_cases hi : p i <;> simp [indicator, hi]
      _ = _ := by simp
  change (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, indicator p i ≤ 1 - d
  rw [← div_eq_inv_mul]
  apply (div_le_iff₀ hN0).mpr
  change d * N ≤ ∑ i ∈ Finset.range N, indicator (fun i => ¬p i) i at hN
  linarith only [hsum, hN, show (1 - d) * (N : ℝ) = N - d * N by ring]

/-- At late faces the end index is within every fixed relative tolerance of the start. -/
theorem ca_faces_eventual_relative_width {a c : ℕ → ℕ} {z : ℕ → ℝ} {k : ℕ} {α γ ε : ℝ}
    (ha : CATailEnumeration a) (hc : CAContactIndices k α a c) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hk : 0 < k) (hα : 0 < α) (hε : 0 < ε) :
    ∀ᶠ j in atTop, (c (j + 1) : ℝ) ≤ (1 + ε) * (c j : ℝ) := by
  let u (j : ℕ) := c j
  let v (j : ℕ) := c (j + 1) - 1
  have hu : Tendsto u atTop atTop := hc.strictMono.tendsto_atTop
  have huv (j : ℕ) : u j ≤ v j := by
    have hh : c j < c (j + 1) := hc.strictMono (Nat.lt_succ_self j)
    dsimp [u, v]
    omega
  have hv : Tendsto v atTop atTop := tendsto_atTop_mono huv hu
  let β := (k : ℝ) - 1 - α
  let C := Real.log ((k : ℝ) / α) + k * γ
  let p := logarithmicSlopeProfile α β C
  have he : Tendsto (fun i => Real.log (caSlope k α a i) - p i) atTop (𝓝 0) :=
    ca_log_slope_asymptotic_of_threshold_scales hk hα ha hz hsc
  have hs := ((he.comp hv).sub (he.comp hu)).div_const (α / 2)
  simp only [sub_self, zero_div] at hs
  have hgap : Tendsto (fun j => Real.log ((v j : ℝ) + 2) - Real.log ((u j : ℝ) + 2))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs ?_ ?_
    · filter_upwards with j
      have hh : (u j : ℝ) ≤ v j := by exact_mod_cast huv j
      exact sub_nonneg.mpr (Real.log_le_log (by positivity) (by linarith only [hh]))
    · filter_upwards [hu.eventually (eventually_logarithmicSlopeProfile_drop_ge (β := β) (C := C) hα)]
        with j hj
      have hh := hj (v j) (huv j)
      have hr := adjacent_face_endpoint_reversal (caX_strictMono ha hα) (ca_adjacentContacts ha hc j)
      have hp := secant_pos (caX_strictMono ha hα) (caY_strictMono ha hk) (Nat.lt_succ_self (u j))
      have hrev : Real.log (caSlope k α a (u j)) ≤ Real.log (caSlope k α a (v j)) :=
        Real.log_le_log hp (hr.1.trans hr.2)
      change (α / 2) * (Real.log ((v j : ℝ) + 2) - Real.log ((u j : ℝ) + 2)) ≤ p (u j) - p (v j) at hh
      apply (le_div_iff₀ (show 0 < α / 2 by positivity)).mpr
      simp only [Function.comp_apply]
      linarith only [hh, hrev]
  have hratio : Tendsto (fun j => ((v j : ℝ) + 2) / ((u j : ℝ) + 2)) atTop (𝓝 1) := by
    have h := Real.continuous_exp.continuousAt.tendsto.comp hgap
    rw [Real.exp_zero] at h
    exact h.congr fun j => by
      simp only [Function.comp_apply, ← Real.log_div (by positivity : (v j : ℝ) + 2 ≠ 0)
        (by positivity : (u j : ℝ) + 2 ≠ 0), Real.exp_log (by positivity : 0 < ((v j : ℝ) + 2) / ((u j : ℝ) + 2))]
  filter_upwards [hratio.eventually (Iio_mem_nhds (show (1 : ℝ) < 1 + ε / 2 by linarith)),
    (tendsto_natCast_atTop_atTop.comp hu).eventually_ge_atTop ((1 + ε) / (ε / 2))] with j hj hju
  change (1 + ε) / (ε / 2) ≤ (u j : ℝ) at hju
  have hlarge := (div_le_iff₀ (show 0 < ε / 2 by positivity)).mp hju
  change ((v j : ℝ) + 2) / ((u j : ℝ) + 2) < 1 + ε / 2 at hj
  have hj' := (div_lt_iff₀ (show 0 < (u j : ℝ) + 2 by positivity)).mp hj
  have hcast : (v j : ℝ) = (c (j + 1) : ℝ) - 1 := by
    simpa only [v, Nat.cast_one] using Nat.cast_sub (R := ℝ) (show 1 ≤ c (j + 1) from (Nat.succ_pos j).trans_le hc.strictMono.le_apply)
  rw [hcast] at hj'
  change (c (j + 1) : ℝ) ≤ (1 + ε) * (u j : ℝ)
  nlinarith only [hj', hlarge]

/-- Mass of completed faces with at least M distinct prime factors in the jump. -/
def completedLargeJumpMass (a c : ℕ → ℕ) (M N : ℕ) : ℝ :=
  ∑ j ∈ (Finset.range N).filter (fun j => c (j + 1) ≤ N),
    if M ≤ omega (a (c (j + 1)) / a (c j)) then (faceLength c j : ℝ) else 0

theorem ca_transition_weighted_large_jumps {a c : ℕ → ℕ} {z : ℕ → ℝ}
    {k M : ℕ} {α γ : ℝ} (ha : CATailEnumeration a) (hc : CAContactIndices k α a c)
    (hz : SharedThresholdCoordinates a z) (hsc : CAThresholdScales a z γ)
    (hk : 1 ≤ k) (hα : 0 < α) (hα' : α < 1) (hM : 0 < M) (hmastro : MastrostefanoInput) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ N : ℕ in atTop, d * (N : ℝ) ≤ completedLargeJumpMass a c M N := by
  let p := RisingPrimeCandidate k α a M
  let good (j : ℕ) := M ≤ omega (a (c (j + 1)) / a (c j))
  have hp := ca_positive_rising_candidates_of_mastrostefano ha hz hsc hk hα hα' hM hmastro
  obtain ⟨d, hd, hmass⟩ := eventual_candidate_mass hp hc.strictMono
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp (hmass.and
    (ca_faces_eventual_relative_width ha hc hz hsc (by omega) hα (show 0 < (1 : ℝ) by norm_num)))
  refine ⟨d / 2, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (c J₀)] with N hN
  obtain ⟨J, hL, hR⟩ := index_in_contact_gap hc.strictMono ((hc.strictMono.monotone (Nat.zero_le J₀)).trans hN)
  have hJ : J₀ ≤ J := by
    by_contra! h
    exact (not_le_of_gt hR) ((hc.strictMono.monotone (Nat.succ_le_of_lt h)).trans hN)
  obtain ⟨hm, hratio⟩ := hJ₀ J hJ
  have hbound (j : ℕ) : intervalMass (indicator p) (c j) (c (j + 1)) ≤
      if good j then (faceLength c j : ℝ) else 0 := by
    by_cases hj : good j
    · simpa only [ite_eq_left hj, faceLength] using intervalMass_indicator_le p (c j) (c (j + 1))
    · rw [ite_eq_right hj, intervalMass]
      apply le_of_eq
      apply Finset.sum_eq_zero
      intro i hi
      obtain ⟨hl, hr⟩ := Finset.mem_Ico.mp hi
      exact ite_eq_right (fun (h : p i) => hj (ca_candidate_forces_jump hk hα hα' ha hc hl hr h))
  have hsub : Finset.range J ⊆ (Finset.range N).filter (fun j => c (j + 1) ≤ N) := by
    intro j hj
    have h := Finset.mem_range.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (h.trans_le (hc.strictMono.le_apply.trans hL)),
      (hc.strictMono.monotone (Nat.succ_le_of_lt h)).trans hL⟩
  have hN' : (N : ℝ) ≤ c (J + 1) := by exact_mod_cast hR.le
  calc
    _ ≤ d * (c J : ℝ) := by
      norm_num at hratio
      nlinarith only [mul_le_mul_of_nonneg_left (hN'.trans hratio) hd.le]
    _ ≤ ∑ j ∈ Finset.range J, intervalMass (indicator p) (c j) (c (j + 1)) := by
      rw [faceMass_sum hc.strictMono]
      exact hm
    _ ≤ ∑ j ∈ Finset.range J, if good j then (faceLength c j : ℝ) else 0 :=
      Finset.sum_le_sum (fun j _ => hbound j)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun j _ _ => by split_ifs <;> positivity)

end

end CAFrequency
