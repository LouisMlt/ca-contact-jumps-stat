module

public import CAFrequency.PrimeWindows
public import CAFrequency.CAThresholdScales
public import CAFrequency.CAPrimeAlignment
public import CACriticalGapBridge

@[expose] public section

open Filter FixedLevelFaithful
open scoped BigOperators Topology

namespace CAFrequency

noncomputable section

/-- Each clean integer window past a fixed initial cutoff gives one block of
the complete numerical CA tail. The first prime is the threshold of its first edge. -/
theorem narrowCleanBlock_of_primeLogWindow {a : ℕ → ℕ} {z : ℕ → ℝ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z) (P : ℕ)
    {width : ℝ} (hw : 0 ≤ width) :
    ∃ P₀ : ℕ, ∀ n m : ℕ, max P P₀ ≤ n → 0 < m →
      (primeLogWindow width n).card = m →
      CleanWindow n ⌊width * Real.log (n : ℝ)⌋₊ →
      ∃ i : ℕ, NarrowCleanBlock a m P width i ∧
        (n : ℝ) ≤ z i ∧ z i ≤ ((n + ⌊width * Real.log (n : ℝ)⌋₊ : ℕ) : ℝ) := by
  classical
  obtain ⟨ell, hell, hellprime⟩ := Nat.exists_infinite_primes 55440
  refine ⟨ell + 1, fun n m hn hm hcard hclean => ?_⟩
  let H := ⌊width * Real.log (n : ℝ)⌋₊
  let S := primeWindow n H
  let p : Fin m → ℕ := S.orderEmbOfFin hcard
  have hpmono : StrictMono p := (S.orderEmbOfFin hcard).strictMono
  have hmem (j : Fin m) : p j ∈ primeWindow n H := S.orderEmbOfFin_mem hcard j
  have hprime (j : Fin m) : Nat.Prime (p j) := (Finset.mem_filter.mp (hmem j)).2
  have hbounds (j : Fin m) : n ≤ p j ∧ p j ≤ n + H :=
    Finset.mem_Icc.mp (Finset.mem_filter.mp (hmem j)).1
  let T (j : Fin m) : SimpleFirstTransition (p j) (criticalValue (p j) 1) :=
    Classical.choice (simple_first_transition_in_clean_window hclean (hmem j))
  have hL (j : Fin m) : GlobalCAMax (criticalValue (p j) 1) (T j).left :=
    ((T j).at_event _).mpr (Or.inl rfl)
  have hR (j : Fin m) : GlobalCAMax (criticalValue (p j) 1) ((T j).left * p j) :=
    ((T j).at_event _).mpr (Or.inr rfl)
  have hleftAllowed (j : Fin m) : D (T j).left := by
    have help : ell < p j := lt_of_lt_of_le (Nat.lt_succ_self _)
      ((le_max_right P (ell + 1)).trans (hn.trans (hbounds j).1))
    have hd : ell ∣ (T j).left := by
      by_contra hb
      have he := Nat.factorization_eq_zero_of_not_dvd hb
      have h := (globalCAMax_iff_exponent_boundaries (T j).left_pos (hL j).2.1).mp
        (hL j) ell hellprime
      rw [he] at h
      exact (not_le_of_gt (critical_first_strictAnti hellprime (hprime j) help)) h.1
    exact ⟨⟨_, hL j⟩, hell.trans (Nat.le_of_dvd (T j).left_pos hd)⟩
  have hrightAllowed (j : Fin m) : D ((T j).left * p j) :=
    ⟨⟨_, hR j⟩, (hleftAllowed j).2.trans (Nat.le_mul_of_pos_right _ (hprime j).pos)⟩
  have hx (j : Fin m) : ∃ i l, a i = (T j).left ∧ a l = (T j).left * p j := by
    obtain ⟨i, hi⟩ := (ha.complete _).mp (hleftAllowed j)
    obtain ⟨l, hl⟩ := (ha.complete _).mp (hrightAllowed j)
    exact ⟨i, l, hi, hl⟩
  choose L R hleft hright using hx
  have hRindex (j : Fin m) : R j = L j + 1 := by
    have hlt : L j < R j := ha.strictMono.lt_iff_lt.mp (by
      rw [hleft, hright]
      exact lt_mul_of_one_lt_right (T j).left_pos (hprime j).one_lt)
    by_contra hne
    have hmid := (T j).consecutive (a (L j + 1)) (tail_state_allowed ha _).1
    apply hmid
    rw [← hright j, ← hleft j]
    exact ⟨ha.strictMono (Nat.lt_succ_self _), ha.strictMono (by omega)⟩
  have hjoin (j l : Fin m) (hjl : j.val + 1 = l.val) : R j = L l := by
    have hpq := hpmono (show j < l by change j.val < l.val; omega)
    apply ha.strictMono.injective
    rw [hright, hleft]
    apply simple_transitions_join (hprime j) (hprime l) hpq (T j) (T l)
    apply critical_free_between_window_primes hclean (hmem j) (hmem l) hpq
    intro q hq h1 h2
    have hqS : q ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨(hbounds j).1.trans h1.le, h2.le.trans (hbounds l).2⟩, hq⟩
    have hr : q ∈ Set.range (S.orderEmbOfFin hcard) := by rw [S.range_orderEmbOfFin hcard]; exact hqS
    obtain ⟨r, hr⟩ := hr
    change p r = q at hr
    have hjr := hpmono.lt_iff_lt.mp (hr.symm ▸ h1 : p j < p r)
    have hrl := hpmono.lt_iff_lt.mp (hr.symm ▸ h2 : p r < p l)
    change j.val < r.val at hjr
    change r.val < l.val at hrl
    omega
  let j₀ : Fin m := ⟨0, hm⟩
  let i := L j₀
  have hindex (j : Fin m) : L j = i + j.val := by
    obtain ⟨t, ht⟩ := j
    induction t with
    | zero => rfl
    | succ t ih =>
      have h := hjoin ⟨t, by omega⟩ ⟨t + 1, ht⟩ rfl
      rw [hRindex, ih (by omega)] at h
      exact h.symm
  have hstep (j : Fin m) : a (i + (j.val + 1)) = a (i + j.val) * p j := by
    rw [← Nat.add_assoc, ← hindex j, ← hRindex j, hright, hleft]
  have hnew (j : Fin m) : ¬ p j ∣ a i := by
    intro hd
    by_cases hj : j = j₀
    · exact (T j₀).fresh (by simpa only [hj, i, hleft] using hd)
    have hlt : p j₀ < p j := hpmono (by change 0 < j.val; by_contra h; exact hj (Fin.ext (by change j.val = 0; omega)))
    have hexp : 1 ≤ (a i).factorization (p j) :=
      (hprime j).factorization_pos_of_dvd ((tail_state_allowed ha i).1.choose_spec.1.ne') hd
    have hleft0 : GlobalCAMax (criticalValue (p j₀) 1) (a i) := by simpa only [i, hleft] using hL j₀
    have h := (globalCAMax_iff_exponent_boundaries hleft0.1 hleft0.2.1).mp
      hleft0 (p j) (hprime j)
    have hh := (h.2.resolve_left (by omega)).trans
      (criticalValue_antitone_exponent (hprime j) (by omega : 1 ≤ 1) hexp)
    exact (not_le_of_gt (critical_first_strictAnti (hprime j₀) (hprime j) hlt)) hh
  have hroot : FreshPrimeEdge a i (p j₀) := ⟨hprime j₀, hnew j₀, by simpa [j₀] using hstep j₀⟩
  refine ⟨i, ⟨p, hpmono, hprime, fun j => (le_max_left P _).trans (hn.trans (hbounds j).1),
    hnew, hstep, ?_⟩, ?_⟩
  · intro j l _
    have hp1 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by have := hclean.1; omega)
    have hlog := Real.log_le_log hp1 (by exact_mod_cast (hbounds j).1 : (n : ℝ) ≤ p j)
    have hH : (H : ℝ) ≤ width * Real.log (n : ℝ) := Nat.floor_le
      (mul_nonneg hw (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by have := hclean.1; omega))))
    have hpL : (n : ℝ) ≤ p j := by exact_mod_cast (hbounds j).1
    have hpR : (p l : ℝ) ≤ (n : ℝ) + H := by exact_mod_cast (hbounds l).2
    linarith only [hpL, hpR, hH, mul_le_mul_of_nonneg_left hlog hw]
  · rw [threshold_eq_prime_of_freshPrimeEdge ha hz hroot]
    exact ⟨by exact_mod_cast (hbounds j₀).1, by exact_mod_cast (hbounds j₀).2⟩

/-- The window accounting uses all CA prefixes, with cutoff just a fixed
fraction below the terminal threshold and logarithmically many starts per edge. -/
theorem cleanWindowAccounting_of_threshold_scales {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) {m : ℕ} (hm : 0 < m) (P : ℕ) {width : ℝ}
    (hw : 0 < width) : CleanWindowAccounting a m P width := by
  classical
  obtain ⟨P₀, hP₀⟩ := narrowCleanBlock_of_primeLogWindow ha hz P hw.le
  let Q (n : ℕ) := (primeLogWindow width n).card = m ∧
    max P P₀ ≤ n ∧ CleanWindow n ⌊width * Real.log (n : ℝ)⌋₊
  let f (n : ℕ) := if hn : Q n then Classical.choose (hP₀ n m hn.2.1 hm hn.1 hn.2.2) else 0
  have hf (n : ℕ) (hn : Q n) : NarrowCleanBlock a m P width (f n) ∧
      (n : ℝ) ≤ z (f n) ∧ z (f n) ≤ ((n + ⌊width * Real.log (n : ℝ)⌋₊ : ℕ) : ℝ) := by
    simpa only [f, dite_eq_left hn] using Classical.choose_spec (hP₀ n m hn.2.1 hm hn.1 hn.2.2)
  let A := width + 2
  have hA : 0 < A := by dsimp [A]; positivity
  have hzTop : Tendsto z atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_logThreshold_atTop hsc)).congr
      (fun i => Real.exp_log (zero_lt_one.trans (hz.2.1 i)))
  have hs := ca_threshold_index_asymptotic_of_threshold_scales hz.2.1 hsc
  have hdiv : Tendsto (fun N => z N / A) atTop atTop := by
    simpa only [div_eq_mul_inv, mul_comm] using hzTop.const_mul_atTop (inv_pos.mpr hA)
  refine ⟨P₀, 4 * (width + 1) * A, by positivity, fun X₀ => ?_⟩
  filter_upwards [hdiv.eventually_ge_atTop (max 2 (X₀ : ℝ)),
    hs.eventually (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)),
    (tendsto_logThreshold_atTop hsc).eventually_ge_atTop 1,
    eventually_ge_atTop (1 : ℕ)] with N hN hscale hlog hN1
  let X := ⌊z N / A⌋₊
  let H := ⌊width * Real.log (X : ℝ)⌋₊
  have hX2 : 2 ≤ X := (Nat.le_floor_iff' (by decide : (2 : ℕ) ≠ 0)).mpr
    (by simpa using (le_max_left 2 (X₀ : ℝ)).trans hN)
  have hnonneg : 0 ≤ z N / A := div_nonneg (zero_lt_one.trans (hz.2.1 N)).le hA.le
  have hX₀ : X₀ ≤ X := (Nat.le_floor_iff hnonneg).mpr
    ((le_max_right 2 (X₀ : ℝ)).trans hN)
  have hXp : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hXA : (X : ℝ) * A ≤ z N := (le_div_iff₀ hA).mp (Nat.floor_le hnonneg)
  have hzA : z N ≤ 2 * A * X := by
    have hh := Nat.lt_floor_add_one (z N / A)
    change z N / A < (X : ℝ) + 1 at hh
    have h := (div_lt_iff₀ hA).mp hh
    have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
    nlinarith only [h, mul_nonneg (sub_nonneg.mpr hX1) hA.le]
  have hXz : (X : ℝ) ≤ z N := by
    dsimp [A] at hXA
    nlinarith only [hXA, hXp, mul_nonneg hXp.le hw.le]
  have hH : (H : ℝ) ≤ width * Real.log (X : ℝ) := Nat.floor_le
    (mul_nonneg hw.le (Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))))
  have hlogX := Real.log_le_log hXp hXz
  have hBN : ((H + 1 : ℕ) : ℝ) * (N : ℝ) ≤ 4 * (width + 1) * A * X := by
    have hB : ((H + 1 : ℕ) : ℝ) ≤ (width + 1) * Real.log (z N) := by
      change 1 ≤ Real.log (z N) at hlog
      push_cast
      linarith only [hH, hlog, mul_le_mul_of_nonneg_left hlogX hw.le]
    have hn' : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hlogp := Real.log_pos (hz.2.1 N)
    change 1 / 2 < (z N / Real.log (z N)) / (N : ℝ) at hscale
    have h := (lt_div_iff₀ hlogp).mp ((lt_div_iff₀ hn').mp hscale)
    calc
      _ ≤ ((width + 1) * Real.log (z N)) * N := mul_le_mul_of_nonneg_right hB hn'.le
      _ ≤ (width + 1) * (2 * z N) := by
        have h' : (N : ℝ) * Real.log (z N) ≤ 2 * z N := by linarith only [h]
        convert mul_le_mul_of_nonneg_left h' (show 0 ≤ width + 1 by positivity) using 1
        ring
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hzA (show 0 ≤ 2 * (width + 1) by positivity)]
  have hHn (n : ℕ) (hn : n < X) (hq : Q n) : ⌊width * Real.log (n : ℝ)⌋₊ ≤ H := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by have := hq.2.2.1; omega)
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left (Real.log_le_log hn0 (by exact_mod_cast hn.le)) hw.le)
  refine ⟨X, H + 1, hX₀, by omega, by omega, hBN, f, ?_, ?_⟩
  · intro n hn hq
    have h := hf n hq
    have hlt : z (f n) < z N := by
      have hh := h.2.2.trans (show (((n + ⌊width * Real.log (n : ℝ)⌋₊ : ℕ) : ℝ)) ≤
        (X : ℝ) + H by exact_mod_cast Nat.add_le_add hn.le (hHn n hn hq))
      have hHX := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hXp) hw.le
      dsimp [A] at hXA
      nlinarith only [hh, hH, hHX, hXA, hXp, hw]
    exact ⟨lt_of_not_ge (fun hge => (not_le_of_gt hlt) (hz.1 hge)), h.1⟩
  · intro i
    let j := ⌊z i⌋₊
    have hincl : (Finset.range X).filter (fun n => Q n ∧ f n = i) ⊆
        Finset.Icc (j - H) j := by
      intro n hn
      obtain ⟨hnX, hq, rfl⟩ := Finset.mem_filter.mp hn
      have he := (hf n hq).2
      have htop : n ≤ j := (Nat.le_floor_iff (zero_lt_one.trans (hz.2.1 (f n))).le).mpr he.1
      have hbot : j ≤ n + H := by
        have hh := Nat.floor_mono he.2
        rw [Nat.floor_natCast] at hh
        exact hh.trans (Nat.add_le_add_left (hHn n (Finset.mem_range.mp hnX) hq) n)
      exact Finset.mem_Icc.mpr ⟨by omega, htop⟩
    have h := Finset.card_le_card hincl
    rw [Nat.card_Icc] at h
    have hcard := h.trans (show j + 1 - (j - H) ≤ H + 1 by omega)
    change (prefixCount (fun n => Q n ∧ f n = i) X : ℝ) ≤ _
    have he : prefixCount (fun n => Q n ∧ f n = i) X =
        ((Finset.range X).filter (fun n => Q n ∧ f n = i)).card := by
      unfold prefixCount
      congr 1
      ext n
      simp only [Finset.mem_filter]
    rw [he]
    exact_mod_cast hcard

theorem ca_positive_rising_candidates_of_mastrostefano {a : ℕ → ℕ} {z : ℕ → ℝ}
    {k m : ℕ} {α γ : ℝ} (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hk : 1 ≤ k) (hα : 0 < α) (hα' : α < 1) (hm : 0 < m)
    (hwin : MastrostefanoInput) : PositiveLowerFrequency (RisingPrimeCandidate k α a m) :=
  positive_rising_candidates_of_mastrostefano ha hk hα hα' hm hwin
    (fun P _ hw => cleanWindowAccounting_of_threshold_scales ha hz hsc hm P hw)

end

end CAFrequency
