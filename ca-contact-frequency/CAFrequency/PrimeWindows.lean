module

public import CAFrequency.Results
public import CACleanWindows
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

open Filter Topology FixedLevelFaithful
open scoped BigOperators

namespace CAFrequency

noncomputable section

/-- The closed interval of Mastrostefano's theorem, counting integer primes. -/
def primeLogWindow (width : ℝ) (n : ℕ) : Finset ℕ :=
  (Finset.Icc n (n + ⌊width * Real.log (n : ℝ)⌋₊)).filter Nat.Prime

/-- The precise qualitative use of Theorem 1.1 of Mastrostefano (2019). -/
def MastrostefanoInput : Prop :=
  ∀ m : ℕ, ∃ width₀ : ℝ, 0 < width₀ ∧ ∀ width : ℝ, 0 < width → width < width₀ →
    PositiveLowerFrequency (fun n => (primeLogWindow width n).card = m)

def NegligibleStarts (bad : ℕ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, (prefixCount bad N : ℝ) ≤ ε * N

theorem positiveFrequency_remove_negligible {p bad : ℕ → Prop}
    (hp : PositiveLowerFrequency p) (hb : NegligibleStarts bad) :
    PositiveLowerFrequency (fun n => p n ∧ ¬bad n) := by
  obtain ⟨d, hd, h⟩ := hp
  refine ⟨d / 2, by positivity, ?_⟩
  filter_upwards [h, hb (d / 2) (by positivity)] with N hN hbad
  linarith only [prefixCount_remove_atMost p bad N, hN, hbad,
    show d * (N : ℝ) = 2 * (d / 2 * N) by ring]

/-- At a fixed higher critical value, all intersecting windows with width
H lie in at most H+1 consecutive integer starts. -/
private theorem prefix_critical_starts_card_le (N H : ℕ) (qa : ℕ × ℕ) :
    ((Finset.Ico 2 N).filter (fun n =>
      firstCritical ((n + H : ℕ) : ℝ) ≤ criticalValue qa.1 qa.2 ∧
        criticalValue qa.1 qa.2 ≤ firstCritical n)).card ≤ H + 1 := by
  classical
  let S := (Finset.Ico 2 N).filter (fun n =>
    firstCritical ((n + H : ℕ) : ℝ) ≤ criticalValue qa.1 qa.2 ∧
      criticalValue qa.1 qa.2 ≤ firstCritical n)
  change S.card ≤ _
  rcases S.eq_empty_or_nonempty with hS | hS
  · simp [hS]
  let v := S.min' hS
  have hv := S.min'_mem hS
  have hv2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hv).1).1
  have hvcrit := (Finset.mem_filter.mp hv).2.1
  have hsub : S ⊆ Finset.Icc v (v + H) := by
    intro n hn
    have hcrit := (Finset.mem_filter.mp hn).2.2
    refine Finset.mem_Icc.mpr ⟨S.min'_le n hn, ?_⟩
    by_contra! hh
    have hlt := firstCritical_strictAnti
      (show (1 : ℝ) < (v + H : ℕ) by exact_mod_cast (show 1 < v + H by omega))
      (show (v + H : ℕ) < (n : ℝ) by exact_mod_cast hh)
    linarith only [hlt, hvcrit, hcrit]
  exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)

theorem spoiled_log_window_starts_negligible (P : ℕ) {width : ℝ} (hw : 0 ≤ width) :
    NegligibleStarts (fun n => ¬ (P ≤ n ∧ CleanWindow n ⌊width * Real.log (n : ℝ)⌋₊)) := by
  classical
  intro ε hε
  let P₀ := max P 2
  let Y (N : ℕ) := (width + 2) * N
  have hscale : Tendsto Y atTop atTop :=
    Tendsto.const_mul_atTop (by linarith) tendsto_natCast_atTop_atTop
  have hlim := ((higherCriticalPairs_quantitative_sparsity 1).comp hscale).const_mul
    ((width + 1) * (width + 2))
  have hlim' : Tendsto (fun N =>
      (width + 1) * (width + 2) * (((higherCriticalPairs (Y N)).card : ℝ) *
        Real.log (Y N) / Y N)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, pow_one, mul_zero] using hlim
  obtain ⟨B, hB⟩ := exists_nat_gt ((P₀ : ℝ) / (ε / 2))
  filter_upwards [hlim'.eventually (gt_mem_nhds (show 0 < ε / 2 by positivity)),
    (Real.tendsto_log_atTop.comp hscale).eventually (eventually_ge_atTop 1),
    eventually_ge_atTop (max 2 B)] with N hlimN hlogY hN
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hY2 : 2 ≤ Y N := by
    dsimp [Y]
    have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
    nlinarith only [hN2, mul_nonneg hw hN0.le]
  let H := ⌊width * Real.log (N : ℝ)⌋₊
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by
    exact_mod_cast (show 1 ≤ N by omega))
  have hH : (H : ℝ) ≤ width * Real.log (N : ℝ) := Nat.floor_le (mul_nonneg hw hlogN)
  have hlogbound : Real.log (N : ℝ) ≤ Real.log (Y N) :=
    Real.log_le_log hN0 (by dsimp [Y]; nlinarith only [mul_nonneg hw hN0.le, hN0])
  change 1 ≤ Real.log (Y N) at hlogY
  have hHB : (H : ℝ) + 1 ≤ (width + 1) * Real.log (Y N) := by
    nlinarith only [hH, hlogY, mul_le_mul_of_nonneg_left hlogbound hw]
  let T := higherCriticalPairs (Y N)
  let F (qa : ℕ × ℕ) := (Finset.Ico 2 N).filter (fun n =>
    firstCritical ((n + H : ℕ) : ℝ) ≤ criticalValue qa.1 qa.2 ∧
      criticalValue qa.1 qa.2 ≤ firstCritical n)
  have hSub : ((Finset.range N).filter (fun n =>
      ¬ (P ≤ n ∧ CleanWindow n ⌊width * Real.log (n : ℝ)⌋₊))) ⊆
        (Finset.range P₀) ∪ T.biUnion F := by
    intro n hn
    obtain ⟨hn, hbad⟩ := Finset.mem_filter.mp hn
    have hnN := Finset.mem_range.mp hn
    by_cases hnp : n < P₀
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr hnp)
    have hP : P ≤ n := (le_max_left P 2).trans (le_of_not_gt hnp)
    have hn2 : 2 ≤ n := (le_max_right P 2).trans (le_of_not_gt hnp)
    have hbad' : ¬ CleanWindow n ⌊width * Real.log (n : ℝ)⌋₊ := fun h => hbad ⟨hP, h⟩
    have hex : ∃ q r : ℕ, Nat.Prime q ∧ 2 ≤ r ∧
        firstCritical ((n + ⌊width * Real.log (n : ℝ)⌋₊ : ℕ) : ℝ) ≤ criticalValue q r ∧
          criticalValue q r ≤ firstCritical n := by
      by_contra hh
      exact hbad' ⟨hn2, fun q r hq hr hc => hh ⟨q, r, hq, hr, hc⟩⟩
    obtain ⟨q, r, hq, hr, hlow, hhigh⟩ := hex
    let J := ⌊width * Real.log (n : ℝ)⌋₊
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hnr : (n : ℝ) ≤ N := by exact_mod_cast hnN.le
    have hjh : J ≤ H := Nat.floor_mono (mul_le_mul_of_nonneg_left
      (Real.log_le_log hn0 hnr) hw)
    have hJ1 : (1 : ℝ) < (n + J : ℕ) := by exact_mod_cast (show 1 < n + J by omega)
    have hH1 : (1 : ℝ) < (n + H : ℕ) := by exact_mod_cast (show 1 < n + H by omega)
    have hny : ((n + H : ℕ) : ℝ) ≤ Y N := by
      push_cast
      dsimp [Y]
      have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hN0) hw
      nlinarith only [hnr, hH, h, hN0, hw]
    have hlow' : firstCritical ((n + H : ℕ) : ℝ) ≤ criticalValue q r :=
      (firstCritical_antitone hJ1 (by exact_mod_cast Nat.add_le_add_left hjh n)).trans hlow
    have hqr : (q, r) ∈ T := (mem_higherCriticalPairs_iff hY2 q r).mpr
      ⟨hq, hr, (firstCritical_antitone hH1 hny).trans hlow'⟩
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨(q, r), hqr, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hn2, hnN⟩, hlow', hhigh⟩⟩)
  have hcard : prefixCount (fun n => ¬ (P ≤ n ∧ CleanWindow n ⌊width * Real.log (n : ℝ)⌋₊)) N ≤
      P₀ + T.card * (H + 1) := by
    have he : prefixCount (fun n => ¬ (P ≤ n ∧ CleanWindow n ⌊width * Real.log (n : ℝ)⌋₊)) N =
        ((Finset.range N).filter (fun n =>
          ¬ (P ≤ n ∧ CleanWindow n ⌊width * Real.log (n : ℝ)⌋₊))).card := by
      unfold prefixCount
      congr 1
      ext n
      simp
    rw [he]
    have h := (Finset.card_le_card hSub).trans (Finset.card_union_le _ _)
    rw [Finset.card_range] at h
    exact h.trans (Nat.add_le_add_left (Finset.card_biUnion_le_card_mul _ _ _
      (fun qa _ => prefix_critical_starts_card_le N H qa)) _)
  have hcard' : ((prefixCount (fun n => ¬ (P ≤ n ∧ CleanWindow n ⌊width * Real.log (n : ℝ)⌋₊)) N : ℕ) : ℝ) ≤
      P₀ + (T.card : ℝ) * ((H : ℝ) + 1) := by exact_mod_cast hcard
  have hP₀ : (P₀ : ℝ) ≤ ε / 2 * N := by
    have hb : (B : ℝ) ≤ N := by exact_mod_cast (show B ≤ N by omega)
    simpa only [mul_comm] using
      (div_le_iff₀ (show 0 < ε / 2 by positivity)).mp (hB.le.trans hb)
  have htail : (T.card : ℝ) * ((H : ℝ) + 1) ≤ ε / 2 * N := by
    calc
      _ ≤ (T.card : ℝ) * ((width + 1) * Real.log (Y N)) :=
        mul_le_mul_of_nonneg_left hHB (Nat.cast_nonneg _)
      _ = ((width + 1) * (width + 2) * ((T.card : ℝ) * Real.log (Y N) / Y N)) * N := by
        dsimp [Y]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hlimN.le hN0.le
  linarith only [hcard', hP₀, htail]

/-- A finite counting interface for passing from integer starts to CA anchors.
The map need only be correct on the eligible starts in the chosen prefix. -/
def WindowAnchorCounting (p q : ℕ → Prop) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X₀ : ℕ, ∀ᶠ N : ℕ in atTop, ∃ X B : ℕ,
    X₀ ≤ X ∧ 0 < X ∧ 0 < B ∧ (B : ℝ) * N ≤ C * X ∧ ∃ f : ℕ → ℕ,
      (∀ n < X, p n → f n < N ∧ q (f n)) ∧
      ∀ i : ℕ, (prefixCount (fun n => p n ∧ f n = i) X : ℝ) ≤ B

theorem positiveFrequency_of_windowAnchorCounting {p q : ℕ → Prop}
    (hp : PositiveLowerFrequency p) (hc : WindowAnchorCounting p q) :
    PositiveLowerFrequency q := by
  classical
  obtain ⟨d, hd, hp⟩ := hp
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 hp
  obtain ⟨C, hC, hc⟩ := hc
  refine ⟨d / C, div_pos hd hC, ?_⟩
  filter_upwards [hc X₀] with N hN
  obtain ⟨X, B, hX, hXpos, hB, hscale, f, hf, hfib⟩ := hN
  let S := (Finset.range X).filter p
  let T := (Finset.range N).filter q
  have hmaps : S.image f ⊆ T := by
    intro i hi
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨hnX, hp⟩ := Finset.mem_filter.mp hn
    obtain ⟨hfn, hp'⟩ := hf n (Finset.mem_range.mp hnX) hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hfn, hp'⟩
  have hupper : (S.card : ℝ) ≤ (B : ℝ) * T.card := by
    rw [Finset.card_eq_sum_card_image f S, Nat.cast_sum]
    calc
      _ ≤ ∑ _ ∈ S.image f, (B : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        have he : (S.filter (fun n => f n = i)).card =
            prefixCount (fun n => p n ∧ f n = i) X := by
          unfold prefixCount
          congr 1
          ext n
          simp [S, and_assoc]
        rw [he]
        exact hfib i
      _ = (B : ℝ) * (S.image f).card := by simp [nsmul_eq_mul, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card hmaps)
        (Nat.cast_nonneg _)
  have hlower : d * (X : ℝ) ≤ S.card := hX₀ X hX
  have hfactor : (B : ℝ) * ((d / C) * N) ≤ d * X := by
    calc
      _ = (d / C) * ((B : ℝ) * N) := by ring
      _ ≤ (d / C) * (C * X) :=
        mul_le_mul_of_nonneg_left hscale (div_nonneg hd.le hC.le)
      _ = _ := by rw [← mul_assoc, div_mul_cancel₀ _ hC.ne']
  exact le_of_mul_le_mul_left (hfactor.trans (hlower.trans hupper))
    (by exact_mod_cast hB)

/-- Account for clean integer starts by assigning them to actual CA blocks. -/
def CleanWindowAccounting (a : ℕ → ℕ) (m P : ℕ) (width : ℝ) : Prop :=
  ∃ P₀ : ℕ, WindowAnchorCounting (fun n => (primeLogWindow width n).card = m ∧
    max P P₀ ≤ n ∧ CleanWindow n ⌊width * Real.log (n : ℝ)⌋₊)
    (NarrowCleanBlock a m P width)

theorem positive_rising_candidates_of_mastrostefano {a : ℕ → ℕ} {k m : ℕ} {α : ℝ}
    (ha : CATailEnumeration a) (hk : 1 ≤ k) (hα : 0 < α) (hα' : α < 1) (hm : 0 < m)
    (hprimeWindows : MastrostefanoInput)
    (haccount : ∀ P : ℕ, ∀ width : ℝ, 0 < width → CleanWindowAccounting a m P width) :
    PositiveLowerFrequency (RisingPrimeCandidate k α a m) := by
  obtain ⟨P, hP⟩ := fresh_ca_abscissa_size ha
  obtain ⟨w, hw, hwin⟩ := hprimeWindows m
  let B : ℝ := 7
  have hB : 0 < B := by norm_num [B]
  let V := 2 * B * ((k : ℝ) + 1)
  have hV : 0 < V := by dsimp [V]; positivity
  let width := min (w / 2) ((1 - α) / V)
  have hwpos : 0 < width := lt_min (by positivity) (div_pos (sub_pos.mpr hα') hV)
  have hwlt : width < w := (min_le_left _ _).trans_lt (by linarith)
  have hwbound : V * width ≤ 1 - α := by
    have h := (le_div_iff₀ hV).mp (min_le_right (w / 2) ((1 - α) / V))
    simpa only [mul_comm] using h
  obtain ⟨P₀, hcount⟩ := haccount P width hwpos
  have hstarts := positiveFrequency_remove_negligible (hwin width hwpos hwlt)
    (spoiled_log_window_starts_negligible (max P P₀) hwpos.le)
  have hclean := positiveFrequency_of_windowAnchorCounting
    (positiveFrequency_mono (fun _ h => ⟨h.1, not_not.mp h.2⟩) hstarts) hcount
  exact positive_rising_candidates_of_narrow_clean_blocks ha hk hα hα' hm hB hwpos hwbound
    (fun i p hp hf hnew _ => hP i p hp hf hnew) hclean

/-- The large-jump branch expressed with the named external prime-window
theorem and the separate arithmetic counting obligation. -/
theorem ca_density_and_large_jumps_of_prime_window_inputs {a c : ℕ → ℕ} {z : ℕ → ℝ}
    {k : ℕ} {α η : ℝ} (hk : 1 ≤ k) (hα : 0 < α) (hα' : α < 1)
    (ha : CATailEnumeration a) (hc : CAContactIndices k α a c)
    (hz : SharedThresholdCoordinates a z) (hη : 1 - α < η)
    (hrev : ThresholdReversalBound (caSlope k α a) z (1 - α))
    (hcrowd : CrowdedWindowsRare (thresholdGaps z) η)
    (hprimeWindows : MastrostefanoInput)
    (haccount : ∀ m : ℕ, 0 < m → ∀ P : ℕ, ∀ width : ℝ, 0 < width →
      CleanWindowAccounting a m P width) :
    PositiveLowerFrequency (fun i => FixedLevelFaithful.Contact k α (a i)) ∧
      ∀ M, PositiveLowerFrequency (fun j => M ≤ FixedLevelFaithful.omega (a (c (j + 1)) / a (c j))) := by
  apply ca_density_and_large_jumps_of_threshold_inputs hk hα hα' ha hc hz hη hrev hcrowd
  intro M
  have h := positive_rising_candidates_of_mastrostefano ha hk hα hα'
    (show 0 < max M 1 by omega) hprimeWindows (haccount _ (by omega))
  apply positiveFrequency_mono _ h
  intro i hi
  obtain ⟨m, hm, hs, S, hcard, hprimes⟩ := hi
  exact ⟨m, hm, hs, S, (le_max_left M 1).trans hcard, hprimes⟩

end
end CAFrequency
