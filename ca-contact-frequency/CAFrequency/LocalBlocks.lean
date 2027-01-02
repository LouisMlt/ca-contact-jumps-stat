module

public import CAFrequency.Arithmetic
public import CAElementaryIntegration

@[expose] public section

open FixedLevelFaithful

namespace CAFrequency

noncomputable section

/-- The already formalized finite-slope bound needs only a fixed upper bound on
log(n)/p and a sufficiently small width depending on k and α. -/
theorem localSlopeLowerBound_pos_of_narrow {t p H α B : ℝ} {k : ℕ}
    (hp : 0 < p) (hL : 1 ≤ Real.log p) (hH : 0 ≤ H) (hB : 0 < B)
    (ht : 0 < t + 2 * Real.log p) (hscale : t + 2 * Real.log p ≤ B * p)
    (hα : α < 1) (hnarrow : 2 * B * ((k : ℝ) + 1) * H ≤ (1 - α) * Real.log p) :
    0 < FixedLevelAudit.localSlopeLowerBound t p H α k := by
  let L := Real.log p
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hd : 0 < (1 - α) * L := mul_pos (sub_pos.mpr hα) hL0
  have he := mul_pos hB hp
  have hmain : (1 - α) * L / (B * p) ≤ (1 - α) * L / (t + 2 * L) :=
    div_le_div_of_nonneg_left hd.le ht hscale
  have herr : H / (p * L) ≤ H / p := by
    apply div_le_div_of_nonneg_left hH hp
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hL hp.le
  have hhalf : ((k : ℝ) + 1) * H / p ≤ ((1 - α) * L / (B * p)) / 2 := by
    have hN : ((k : ℝ) + 1) * H ≤ (1 - α) * L / (2 * B) := by
      apply (le_div_iff₀ (show 0 < 2 * B by positivity)).mpr
      simpa only [mul_comm, mul_left_comm, mul_assoc] using hnarrow
    calc
      _ ≤ ((1 - α) * L / (2 * B)) / p := (div_le_div_iff_of_pos_right hp).mpr hN
      _ = _ := by rw [div_div, div_div]; congr 1; ring
  have herrorSum : (k : ℝ) * H / p + H / p = ((k : ℝ) + 1) * H / p := by ring
  have hq : 0 < (1 - α) * L / (B * p) := div_pos hd he
  unfold FixedLevelAudit.localSlopeLowerBound
  change 0 < (1 - α) * L / (t + 2 * L) - (k : ℝ) * H / p - H / (p * L)
  linarith only [hmain, herr, hhalf, herrorSum, hq]

theorem ca_slope_rises_across_narrow_fresh_pair {a : ℕ → ℕ} {i p q k : ℕ} {α B H : ℝ}
    (ha : CATailEnumeration a) (hk : 1 ≤ k) (hα : 0 < α) (hα' : α < 1)
    (hp : Nat.Prime p) (hq : Nat.Prime q) (hpq : p < q)
    (hpn : ¬p ∣ a i) (hqn : ¬q ∣ a i)
    (hpstep : a (i + 1) = a i * p) (hqstep : a (i + 1 + 1) = a (i + 1) * q)
    (hL : 1 ≤ Real.log (p : ℝ)) (hB : 0 < B) (hH : 0 ≤ H) (hgap : (q : ℝ) - p ≤ H)
    (hscale : Real.log (a i : ℝ) + 2 * Real.log (p : ℝ) ≤ B * p)
    (hnarrow : 2 * B * ((k : ℝ) + 1) * H ≤ (1 - α) * Real.log (p : ℝ)) :
    caSlope k α a i < caSlope k α a (i + 1) := by
  have hn : 1 < a i := by
    have := (tail_state_allowed ha i).2
    omega
  have hlog : 0 < Real.log (a i : ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hl := localSlopeLowerBound_pos_of_narrow (show (0 : ℝ) < p by exact_mod_cast hp.pos)
    hL hH hB (by linarith) hscale hα' hnarrow
  change slope k α (a i) (a (i + 1)) < slope k α (a (i + 1)) (a (i + 1 + 1))
  rw [hqstep, hpstep]
  exact local_slope_strict_of_positive_bound hn hk hp hq hpq hpn hqn hgap hα hα' hl

/-- An actual block of successive CA states with distinct increasing prime
labels and a uniform logarithmic bound on all internal adjacent prime gaps. -/
def NarrowCleanBlock (a : ℕ → ℕ) (m P : ℕ) (width : ℝ) (i : ℕ) : Prop :=
  ∃ p : Fin m → ℕ, StrictMono p ∧ (∀ r, Nat.Prime (p r)) ∧ (∀ r, P ≤ p r) ∧ (∀ r, ¬p r ∣ a i) ∧
    (∀ r : Fin m, a (i + (r.val + 1)) = a (i + r.val) * p r) ∧
    ∀ (r t : Fin m), r.val + 1 = t.val →
      (p t : ℝ) - p r ≤ width * Real.log (p r : ℝ)

theorem positive_rising_candidates_of_narrow_clean_blocks
    {a : ℕ → ℕ} {k m P : ℕ} {α B width : ℝ}
    (ha : CATailEnumeration a) (hk : 1 ≤ k) (hα : 0 < α) (hα' : α < 1) (hm : 0 < m)
    (hB : 0 < B) (hwidth_pos : 0 < width) (hwidth : 2 * B * ((k : ℝ) + 1) * width ≤ 1 - α)
    (hsize : ∀ i p : ℕ, P ≤ p → Nat.Prime p → ¬p ∣ a i → a (i + 1) = a i * p →
      1 ≤ Real.log (p : ℝ) ∧ Real.log (a i : ℝ) + 2 * Real.log (p : ℝ) ≤ B * p)
    (hblocks : PositiveLowerFrequency (NarrowCleanBlock a m P width)) :
    PositiveLowerFrequency (RisingPrimeCandidate k α a m) := by
  apply positiveFrequency_mono _ hblocks
  intro i hi
  obtain ⟨p, hp, hprime, hcut, hfresh, hstep, hclose⟩ := hi
  -- A prime absent at the first vertex remains absent until its own step.
  have hnew (t : Fin m) (r : ℕ) (hr : r ≤ t.val) : ¬p t ∣ a (i + r) := by
    induction r with
    | zero => simpa using hfresh t
    | succ r ih =>
      let u : Fin m := ⟨r, by omega⟩
      rw [hstep u]
      intro h
      rcases (hprime t).dvd_mul.mp h with h | h
      · exact ih (by omega) h
      · have hlt : p u < p t := hp (show u < t by exact hr)
        have hle := Nat.le_of_dvd (hprime u).pos h
        omega
  apply risingPrimeCandidate_of_steps hm le_rfl p hprime hp.injective hfresh hstep
  intro j hj hj'
  let r : Fin m := ⟨j - i, by omega⟩
  let t : Fin m := ⟨j - i + 1, by omega⟩
  have hr : i + r.val = j := by dsimp [r]; omega
  have hr' : i + (r.val + 1) = j + 1 := by omega
  have ht : i + t.val = j + 1 := by dsimp [t]; omega
  have ht' : i + (t.val + 1) = j + 1 + 1 := by omega
  have hpa := hstep r
  have hqa := hstep t
  rw [hr, hr'] at hpa
  rw [ht, ht'] at hqa
  have hpn := hnew r r.val le_rfl
  have hqn := hnew t r.val (by dsimp [r, t]; omega)
  rw [hr] at hpn hqn
  obtain ⟨hlog, hs⟩ := hsize j (p r) (hcut r) (hprime r) hpn hpa
  apply ca_slope_rises_across_narrow_fresh_pair ha hk hα hα' (hprime r) (hprime t)
    (hp (show r < t by exact Nat.lt_succ_self _)) hpn hqn hpa hqa hlog hB
    (show 0 ≤ width * Real.log (p r : ℝ) by positivity) (hclose r t rfl) hs
  calc
    _ = (2 * B * ((k : ℝ) + 1) * width) * Real.log (p r : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hwidth (by linarith)

theorem fresh_ca_abscissa_size {a : ℕ → ℕ} (ha : CATailEnumeration a) :
    ∃ P : ℕ, ∀ i p : ℕ, P ≤ p → Nat.Prime p → ¬p ∣ a i →
      1 ≤ Real.log (p : ℝ) ∧ Real.log (a i : ℝ) + 2 * Real.log (p : ℝ) ≤ 7 * p := by
  obtain ⟨P, hP⟩ := eventually_fresh_CA_size_bound
  obtain ⟨Q, hQ⟩ := exists_nat_gt (Real.exp 1)
  refine ⟨max P Q, fun i p hp hf hnew => ?_⟩
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hf.pos
  have hQp : (Q : ℝ) ≤ p := by exact_mod_cast (le_max_right P Q).trans hp
  have ha' := hP p (a i) ((le_max_left P Q).trans hp) hf (tail_state_allowed ha i).1 hnew
  have hlog := Real.log_le_sub_one_of_pos hp0
  exact ⟨(Real.le_log_iff_exp_le hp0).mpr (hQ.le.trans hQp), by linarith only [ha', hlog]⟩

end
end CAFrequency
