module

public import CAFrequency.CAUnweightedSieve
public import CAFrequency.GuardMoments

@[expose] public section

open Filter Set FixedLevelFaithful
open scoped BigOperators Topology

namespace CAFrequency

noncomputable section

def guardIntegerRadius (T : ℝ) (X : ℕ) : ℕ := ⌈T * Real.log (X : ℝ)⌉₊

def CleanGuard (T : ℝ) (X n : ℕ) : Prop :=
  CleanWindow (n - guardIntegerRadius T X) (2 * guardIntegerRadius T X)

theorem cleanGuard_noHigher {T : ℝ} {X n : ℕ} (hR : guardIntegerRadius T X ≤ n)
    (hclean : CleanGuard T X n) {y : ℝ} (hy : 1 < y)
    (hd : |y - (n : ℝ)| ≤ T * Real.log (X : ℝ)) {p b : ℕ} (hp : p.Prime) (hb : 2 ≤ b) :
    criticalValue p b ≠ firstCritical y := by
  intro he
  let R := guardIntegerRadius T X
  have hg := hd.trans (Nat.le_ceil (T * Real.log (X : ℝ)))
  change |y - (n : ℝ)| ≤ (R : ℝ) at hg
  rw [abs_le] at hg
  have hl : ((n - R : ℕ) : ℝ) ≤ y := by rw [Nat.cast_sub hR]; linarith only [hg.1]
  have hr : y ≤ ((n - R + 2 * R : ℕ) : ℝ) := by
    rw [show n - R + 2 * R = n + R by omega, Nat.cast_add]
    linarith only [hg.2]
  have hleft : 1 < ((n - R : ℕ) : ℝ) := by
    exact_mod_cast (show 1 < n - R by have := hclean.1; dsimp [R]; omega)
  exact hclean.2 p b hp hb (he ▸
    ⟨firstCritical_antitone hy hr, firstCritical_antitone hleft hl⟩)

private theorem cleanGuard_simple_edge {a : ℕ → ℕ} {z : ℕ → ℝ} {T : ℝ} {X n i : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hR : guardIntegerRadius T X ≤ n) (hclean : CleanGuard T X n)
    (hd : |z i - (n : ℝ)| ≤ T * Real.log (X : ℝ)) : ∃ p, SimpleFreshPrimeEdge a i p := by
  by_contra hb
  obtain ⟨p, b, hp, hb, he⟩ := higher_event_of_not_simpleFreshPrimeEdge ha hz hb
  exact cleanGuard_noHigher hR hclean (hz.2.1 i) hd hp hb he

private theorem eq_centre_prime_of_isolated {w H : ℝ} {X n p q : ℕ}
    (hpc : p ∈ centrePrimes w X n) (hI : IsolatedCentre w H X n) (hq : q ∈ guardPrimes H X n) :
    q = p := by
  have hqC : q ∈ centrePrimes w X n := by
    by_contra h
    have hh := Finset.mem_sdiff.mpr ⟨hq, h⟩
    have he := Finset.card_eq_zero.mp hI.2
    exact Finset.notMem_empty q (he ▸ hh)
  have he := Finset.card_le_one.mp hI.1.le
  exact he q hqC p hpc

/-- A reversal in a clean window would force a violation of the appropriate
side of the exterior count bound. -/
theorem protected_prime_start_excludes_reversal {a : ℕ → ℕ} {z : ℕ → ℝ}
    {β w H T : ℝ} {X n p i j : ℕ} {right : Bool}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z) (hβ : 0 < β)
    (hw : 0 < w) (hwH : w < H) (hX : 1 < X)
    (hR : guardIntegerRadius T X ≤ n) (hclean : CleanGuard T X n)
    (hstart : ProtectedPrimeStart β w H T X n) (hp : p ∈ centrePrimes w X n)
    (hpi : z i = p) (hdir : if right then i < j else j < i)
    (hTi : |z i - (n : ℝ)| ≤ T * Real.log (X : ℝ))
    (hTj : |z j - (n : ℝ)| ≤ T * Real.log (X : ℝ))
    (hwidth : |z j - z i| ≤ β * (((max i j - min i j : ℕ) : ℝ) + 1) * Real.log (X : ℝ)) :
    False := by
  classical
  let L := Real.log (X : ℝ)
  let s : ℝ := if right then 1 else -1
  let u := min i j
  let v := max i j
  let F := (Finset.Icc u v).erase i
  let t := s * (z j - (n : ℝ)) / L
  let f (r : ℕ) := ⌊z r⌋₊
  have hL : 0 < L := Real.log_pos (by exact_mod_cast hX)
  have hH : 0 < H := hw.trans hwH
  have hmem (r : ℕ) (hr : r ∈ F) : r ≠ i ∧ u ≤ r ∧ r ≤ v := by
    simpa only [F, Finset.mem_erase, Finset.mem_Icc] using hr
  have hFu : i ∈ Finset.Icc u v := Finset.mem_Icc.mpr ⟨min_le_left _ _, le_max_left _ _⟩
  have hcard : F.card = v - u := by
    dsimp only [F]
    rw [Finset.card_erase_of_mem hFu, Nat.card_Icc]
    omega
  have hsimple (r : ℕ) (hr : r ∈ F) : ∃ q, SimpleFreshPrimeEdge a r q := by
    have hh := hmem r hr
    have hlo := hz.1 hh.2.1
    have hhi := hz.1 hh.2.2
    have hi := abs_le.mp hTi
    have hj := abs_le.mp hTj
    apply cleanGuard_simple_edge ha hz hR hclean
    apply abs_le.mpr
    dsimp only [u, v] at hlo hhi
    rcases le_total i j with hij | hji
    · rw [min_eq_left hij] at hlo
      rw [max_eq_right hij] at hhi
      exact ⟨by linarith only [hi.1, hlo], by linarith only [hj.2, hhi]⟩
    · rw [min_eq_right hji] at hlo
      rw [max_eq_left hji] at hhi
      exact ⟨by linarith only [hj.1, hlo], by linarith only [hi.2, hhi]⟩
  have hiSimple := cleanGuard_simple_edge ha hz hR hclean hTi
  obtain ⟨p', hp'⟩ := hiSimple
  have hep : p' = p := by
    have h := (threshold_eq_prime_of_freshPrimeEdge ha hz hp'.1).symm.trans hpi
    exact_mod_cast h
  subst p'
  have hfcoord (r : ℕ) (hr : r ∈ F) : z r = f r ∧ SimpleFreshPrimeEdge a r (f r) := by
    obtain ⟨q, hq⟩ := hsimple r hr
    have he := threshold_eq_prime_of_freshPrimeEdge ha hz hq.1
    simpa only [f, he, Nat.floor_natCast] using (show (q : ℝ) = q ∧ SimpleFreshPrimeEdge a r q from ⟨rfl, hq⟩)
  have hinj : Set.InjOn f F := fun _ h₁ _ h₂ he =>
    simpleFreshPrimeEdge_unique_index ha hz (hfcoord _ h₁).2 (he ▸ (hfcoord _ h₂).2)
  have hcent := (mem_centrePrimes hX.le).mp hp
  have hmap (r : ℕ) (hr : r ∈ F) : f r ∈ exteriorPrimes right H t X n := by
    obtain ⟨hne, hlu, hrv⟩ := hmem r hr
    have he : f r ≠ p := fun h => hne (simpleFreshPrimeEdge_unique_index ha hz
      ((h ▸ (hfcoord r hr).2) : SimpleFreshPrimeEdge a r p) hp')
    have hq := (hfcoord r hr).2.1.1
    have houtside : H * L < |(f r : ℝ) - n| := by
      by_contra! h
      exact he (eq_centre_prime_of_isolated hp hstart.1 (mem_guardPrimes.mpr ⟨hq, h⟩))
    have hrOff : primeOffset right n (f r) = s * (z r - (n : ℝ)) := by
      rw [(hfcoord r hr).1]
      cases right <;> simp [primeOffset, s]
    have hfR : s * (z r - (n : ℝ)) ≤ s * (z j - (n : ℝ)) := by
      cases right
      · change j < i at hdir
        have h := hz.1 (show j ≤ r by simpa only [u, min_eq_right hdir.le] using hlu)
        simp only [s, Bool.false_eq_true, ite_false]
        linarith only [h]
      · change i < j at hdir
        have h := hz.1 (show r ≤ j by simpa only [v, max_eq_right hdir.le] using hrv)
        simp only [s, ite_true]
        linarith only [h]
    have hfL : H * L < primeOffset right n (f r) := by
      rw [abs_sub_comm] at houtside
      cases right
      · change j < i at hdir
        have h := hz.1 (show r ≤ i by simpa only [v, max_eq_left hdir.le] using hrv)
        have h' : (f r : ℝ) - n ≤ H * L := by
          rw [← (hfcoord r hr).1]
          rw [hpi] at h
          exact (sub_le_sub_right h _).trans (hcent.2.2.trans (mul_le_mul_of_nonneg_right hwH.le hL.le))
        simp only [primeOffset, Bool.false_eq_true, ite_false]
        by_contra! h
        exact houtside.not_ge (abs_le.mpr ⟨by linarith only [h'], h⟩)
      · change i < j at hdir
        have h := hz.1 (show i ≤ r by simpa only [u, min_eq_left hdir.le] using hlu)
        have hnonneg : (n : ℝ) ≤ f r := by
          rw [hpi, (hfcoord r hr).1] at h
          exact hcent.2.1.le.trans h
        rw [abs_of_nonpos (sub_nonpos.mpr hnonneg)] at houtside
        simpa [primeOffset] using houtside
    refine (mem_exteriorPrimes hH.le hX.le).mpr ⟨hq, hfL, ?_⟩
    rwa [hrOff, show t * Real.log (X : ℝ) = s * (z j - (n : ℝ)) by
      change s * (z j - (n : ℝ)) / L * L = _
      rw [div_mul_cancel₀ _ hL.ne']]
  have hj : j ∈ F := Finset.mem_erase.mpr ⟨by cases right <;> simp at hdir <;> omega,
    Finset.mem_Icc.mpr ⟨min_le_right _ _, le_max_right _ _⟩⟩
  have ht := (mem_exteriorPrimes hH.le hX.le).mp (hmap j hj)
  have hHt : H < t := by
    have hh := ht.2.1.trans_le ht.2.2
    exact lt_of_mul_lt_mul_right hh hL.le
  have htT : t ≤ T := by
    have hb : s * (z j - (n : ℝ)) ≤ T * L := by
      have hh := abs_le.mp hTj
      cases right <;> simp [s] <;> linarith only [hh.1, hh.2]
    exact (div_le_iff₀ hL).mpr hb
  have hcard' : ((v - u : ℕ) : ℝ) ≤ (exteriorPrimes right H t X n).card := by
    exact_mod_cast hcard ▸ Finset.card_le_card_of_injOn f hmap hinj
  have hwidth' := hwidth
  change |z j - z i| ≤ β * (((v - u : ℕ) : ℝ) + 1) * L at hwidth'
  have htub : t ≤ β * (((v - u : ℕ) : ℝ) + 1) + w := by
    apply (div_le_iff₀ hL).mpr
    have h₁ : s * (z j - z i) ≤ |z j - z i| := by
      cases right
      · simpa [s, neg_sub] using neg_le_abs (z j - z i)
      · simpa [s] using le_abs_self (z j - z i)
    have h₂ : s * (z i - (n : ℝ)) ≤ w * L := by
      rw [hpi]
      cases right <;> simp [s]
      · linarith only [hcent.2.1, mul_pos hw hL]
      · linarith only [hcent.2.2]
    nlinarith only [h₁.trans hwidth', h₂,
      show s * (z j - (n : ℝ)) = s * (z j - z i) + s * (z i - (n : ℝ)) by ring]
  have hcontra := hstart.2 right t hHt htT
  have h := (lt_div_iff₀ hβ).mp
    (show (exteriorPrimes right H t X n).card + (1 + w / β) < t / β by linarith only [hcontra])
  rw [add_mul, add_mul, one_mul, div_mul_cancel₀ _ hβ.ne'] at h
  nlinarith only [h, htub, mul_le_mul_of_nonneg_right hcard' hβ.le]

private theorem logarithmic_guard_radius_small {T : ℝ} (hT : 0 < T) :
    ∀ᶠ X : ℕ in atTop, 2 * guardIntegerRadius T X ≤ X := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hl : Tendsto (fun X : ℕ => Real.log (X : ℝ) / (X : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_mul, zero_add, add_zero, pow_one] using h
  filter_upwards [hl.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / (4 * T) by positivity)),
    eventually_ge_atTop (4 : ℕ)] with X hX hX4
  have hX4' : (4 : ℝ) ≤ X := by exact_mod_cast hX4
  have hX0 : 0 < (X : ℝ) := by linarith
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ X by linarith)
  have hc := Nat.ceil_lt_add_one (mul_nonneg hT.le hlog)
  have hh := (div_lt_iff₀ hX0).mp hX
  have hb := mul_le_mul_of_nonneg_left hh.le (show 0 ≤ 4 * T by positivity)
  have he : (4 * T) * (1 / (4 * T) * (X : ℝ)) = X := by field_simp [hT.ne']
  rw [he] at hb
  exact_mod_cast (show (2 : ℝ) * (guardIntegerRadius T X : ℝ) ≤ X by
    dsimp [guardIntegerRadius]
    nlinarith only [hc, hb, hX4'])

theorem bad_cleanGuard_dyadic_fraction_zero {T : ℝ} (hT : 0 < T) {e : ℝ} (he : 0 < e) :
    ∀ᶠ X : ℕ in atTop, dyadicGoodFraction (fun n => ¬CleanGuard T X n) X ≤ e := by
  classical
  let w := 4 * T + 4
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have ht : Tendsto (fun X : ℕ => X + 1 + X) atTop atTop :=
    tendsto_atTop_mono (fun _ => by dsimp; omega) tendsto_id
  have hl : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [(ht.eventually (spoiled_log_window_starts_negligible 2 hw (e / 3) (by positivity))),
    logarithmic_guard_radius_small hT, hl.eventually_ge_atTop (max 1 (2 * Real.log 2)),
    eventually_ge_atTop (4 : ℕ)] with X hS hR hlog hX
  let R := guardIntegerRadius T X
  let f (n : ℕ) := n - R
  let B := dyadicGoodStarts (fun n => ¬CleanGuard T X n) X
  let A := (Finset.range (X + 1 + X)).filter (fun n =>
    ¬(2 ≤ n ∧ CleanWindow n ⌊w * Real.log (n : ℝ)⌋₊))
  have hlog₁ : 1 ≤ Real.log (X : ℝ) := (le_max_left _ _).trans hlog
  have hlog₂ : 2 * Real.log 2 ≤ Real.log (X : ℝ) := (le_max_right _ _).trans hlog
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hmap (n : ℕ) (hn : n ∈ B) : f n ∈ A := by
    obtain ⟨hnM, hbad⟩ := mem_dyadicGoodStarts.mp hn
    obtain ⟨hleft, hright⟩ := Finset.mem_Ioc.mp hnM
    have hf2 : 2 ≤ f n := by dsimp [f, R] at *; omega
    have hfN : f n < X + 1 + X := by dsimp [f]; omega
    have hfr : (X : ℝ) / 2 ≤ f n := by
      apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      exact_mod_cast (show X ≤ f n * 2 by dsimp [f, R] at *; omega)
    have h := Real.log_le_log (div_pos hX0 (by norm_num)) hfr
    rw [Real.log_div hX0.ne' (by norm_num : (2 : ℝ) ≠ 0)] at h
    have hlogf : Real.log (X : ℝ) / 2 ≤ Real.log (f n : ℝ) := by linarith only [h, hlog₂]
    have hwidth : 2 * R ≤ ⌊w * Real.log (f n : ℝ)⌋₊ := by
      have hh := Nat.ceil_lt_add_one (mul_nonneg hT.le (by linarith only [hlog₁]))
      change (R : ℝ) < T * Real.log (X : ℝ) + 1 at hh
      have hnonneg : 0 ≤ w * Real.log (f n : ℝ) := mul_nonneg hw (by linarith only [hlog₁, hlogf])
      apply (Nat.le_floor_iff hnonneg).mpr
      push_cast
      dsimp [w]
      nlinarith only [hh, hlog₁, mul_le_mul_of_nonneg_left hlogf (show 0 ≤ 4 * T + 4 by positivity)]
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hfN, ?_⟩
    rintro ⟨_, hclean⟩
    apply hbad
    refine ⟨hf2, fun p b hp hb hcrit => hclean.2 p b hp hb ⟨?_, hcrit.2⟩⟩
    have hz : 1 < ((f n + 2 * R : ℕ) : ℝ) := by exact_mod_cast (show 1 < f n + 2 * R by omega)
    exact (firstCritical_antitone hz
      (by exact_mod_cast Nat.add_le_add_left hwidth (f n))).trans hcrit.1
  have hinj : Set.InjOn f B := by
    intro n hn m hm he
    have hn' := (Finset.mem_Ioc.mp (mem_dyadicGoodStarts.mp hn).1).1
    have hm' := (Finset.mem_Ioc.mp (mem_dyadicGoodStarts.mp hm).1).1
    dsimp [f, R] at he
    omega
  have hc : (B.card : ℝ) ≤ A.card := by exact_mod_cast Finset.card_le_card_of_injOn f hmap hinj
  have heq : prefixCount (fun n => ¬(2 ≤ n ∧ CleanWindow n ⌊w * Real.log (n : ℝ)⌋₊)) (X + 1 + X) = A.card := by
    unfold prefixCount
    congr 1
    ext n
    simp [A]
  change (prefixCount (fun n => ¬(2 ≤ n ∧ CleanWindow n ⌊w * Real.log (n : ℝ)⌋₊)) (X + 1 + X) : ℝ)
    ≤ (e / 3) * ((X + 1 + X : ℕ) : ℝ) at hS
  rw [heq] at hS
  change (B.card : ℝ) / (X : ℝ) ≤ e
  apply (div_le_iff₀ hX0).mpr
  push_cast at hS
  have hX1 : (1 : ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  nlinarith only [hc, hS, mul_nonneg he.le (sub_nonneg.mpr hX1)]

theorem clean_protected_starts_positive {β w H d T : ℝ} (hT : 0 < T) (hd : 0 < d)
    (h : ∀ᶠ X in atTop, d ≤ dyadicGoodFraction (ProtectedPrimeStart β w H T X) X) :
    ∀ᶠ X in atTop, d / 2 ≤ dyadicGoodFraction (fun n =>
      ProtectedPrimeStart β w H T X n ∧ CleanGuard T X n) X := by
  classical
  filter_upwards [h, bad_cleanGuard_dyadic_fraction_zero hT (show 0 < d / 2 by positivity),
    eventually_ge_atTop (1 : ℕ)] with X hP hB hX
  let A := dyadicGoodStarts (ProtectedPrimeStart β w H T X) X
  let B := dyadicGoodStarts (fun n => ¬CleanGuard T X n) X
  let C := dyadicGoodStarts (fun n => ProtectedPrimeStart β w H T X n ∧ CleanGuard T X n) X
  have hs : A ⊆ C ∪ B := by
    intro n hn
    obtain ⟨hl, hp⟩ := mem_dyadicGoodStarts.mp hn
    by_cases h : CleanGuard T X n
    · exact Finset.mem_union_left _ (mem_dyadicGoodStarts.mpr ⟨hl, hp, h⟩)
    · exact Finset.mem_union_right _ (mem_dyadicGoodStarts.mpr ⟨hl, h⟩)
  have hcard : (A.card : ℝ) ≤ C.card + (B.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  change d ≤ (A.card : ℝ) / (X : ℝ) at hP
  change (B.card : ℝ) / (X : ℝ) ≤ d / 2 at hB
  change d / 2 ≤ (C.card : ℝ) / (X : ℝ)
  apply (le_div_iff₀ hX0).mpr
  have h₁ := (le_div_iff₀ hX0).mp hP
  have h₂ := (div_le_iff₀ hX0).mp hB
  linarith only [hcard, h₁, h₂, show d * (X : ℝ) = 2 * (d / 2 * X) by ring]

/-- The selected prime forms a genuine locally ordered elementary edge.
All nearby comparisons are made in the complete numerical enumeration. -/
theorem dyadic_protected_start_gives_local_edge {a : ℕ → ℕ} {z : ℕ → ℝ}
    {k : ℕ} {α γ β w H : ℝ} (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hk : 0 < k) (hα : 0 < α) (hα' : α < 1)
    (hβ : 1 - α < β) (hw : 0 < w) (hwH : w < H) (Q : ℕ) :
    ∃ T : ℝ, 0 < T ∧ ∀ᶠ X : ℕ in atTop, ∀ n ∈ Finset.Ioc X (2 * X),
      ProtectedPrimeStart β w H T X n → CleanGuard T X n →
      ∃ i p : ℕ, SimpleFreshPrimeEdge a i p ∧ LocalSlopeOrder (caSlope k α a) Q i ∧
        p ∈ centrePrimes w X n ∧ (p : ℝ) ≤ 3 * (X : ℝ) := by
  classical
  have hb : 0 < β := (sub_pos.mpr hα').trans hβ
  obtain ⟨b, hbδ, hbβ⟩ := exists_between hβ
  have hb0 : 0 < b := (sub_pos.mpr hα').trans hbδ
  have hH := hw.trans hwH
  let T := H + β * ((Q : ℝ) + 1) + w
  have hT : 0 < T := by dsimp [T]; positivity
  have hTw : w ≤ T := le_add_of_nonneg_left (by positivity)
  obtain ⟨U, hU⟩ := eventually_atTop.1
    ((ca_threshold_reversal_bound ha hz hsc hk hα hα') (b - (1 - α)) (sub_pos.mpr hbδ))
  obtain ⟨I, hI⟩ := eventually_atTop.1 ((ca_reversal_endpoints_located ha hz hsc hk hα).1 U)
  obtain ⟨P₀, hP₀⟩ := narrowCleanBlock_of_primeLogWindow ha hz 0 (show (0 : ℝ) ≤ 0 by rfl)
  let A := max U I
  obtain ⟨X₀, hX₀⟩ := exists_nat_gt (z A)
  have hl : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlogOver : Tendsto (fun X : ℕ => Real.log (X : ℝ) / (X : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, one_mul, zero_add, add_zero, pow_one] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨T, hT, ?_⟩
  filter_upwards [logarithmic_guard_radius_small hT, eventually_ge_atTop (max 2 (max P₀ X₀)),
    hl.eventually_ge_atTop (b * Real.log 3 / (β - b)),
    hlogOver.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / w by positivity))]
    with X hR hX hlog hwidth n hn hstart hclean
  have hX2 : 1 < X := by omega
  have hX0 : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hL := Real.log_pos (by exact_mod_cast hX2 : (1 : ℝ) < X)
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (by rw [hstart.1.1]; decide : 0 < (centrePrimes w X n).card)
  have hpC := (mem_centrePrimes hX2.le).mp hp
  have hnp : n < p := by exact_mod_cast hpC.2.1
  have hXR := (Finset.mem_Ioc.mp hn).1
  have hRn : guardIntegerRadius T X ≤ n := by omega
  have hdistp : |(p : ℝ) - n| ≤ T * Real.log (X : ℝ) := by
    rw [abs_of_pos (sub_pos.mpr hpC.2.1)]
    exact hpC.2.2.trans (mul_le_mul_of_nonneg_right hTw hL.le)
  have hcleanp : CleanWindow p 0 := by
    refine ⟨hpC.1.two_le, fun q d hq hd hcrit => ?_⟩
    exact cleanGuard_noHigher hRn hclean (by exact_mod_cast hpC.1.one_lt : (1 : ℝ) < p)
      hdistp hq hd (le_antisymm hcrit.2 (by simpa only [Nat.add_zero] using hcrit.1))
  have hcard : (primeLogWindow 0 p).card = 1 := by
    simp [primeLogWindow, Finset.filter_singleton, show Nat.Prime p from hpC.1]
  obtain ⟨i, _, hilo, hihi⟩ := hP₀ p 1 (by omega) (by decide)
    hcard (by simpa only [zero_mul, Nat.floor_zero] using hcleanp)
  have he : z i = p := le_antisymm (by simpa only [zero_mul, Nat.floor_zero, Nat.add_zero] using hihi) hilo
  have hdisti : |z i - (n : ℝ)| ≤ T * Real.log (X : ℝ) := by simpa only [he] using hdistp
  obtain ⟨p', hp'⟩ := cleanGuard_simple_edge ha hz hRn hclean hdisti
  have hpEq : p' = p := by
    have hh := (threshold_eq_prime_of_freshPrimeEdge ha hz hp'.1).symm.trans he
    exact_mod_cast hh
  subst p'
  have hbX : (p : ℝ) ≤ 3 * (X : ℝ) := by
    have hn' : (n : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn).2
    have h := (div_lt_iff₀ hX0).mp hwidth
    have hh := mul_le_mul_of_nonneg_left h.le hw.le
    rw [← mul_assoc, mul_one_div_cancel hw.ne', one_mul] at hh
    linarith only [hn', hh, hpC.2.2]
  have hiA : A ≤ i := by
    by_contra! h
    have hh := hz.1 h.le
    rw [he] at hh
    exact (not_lt_of_ge hh) (hX₀.trans_le (by exact_mod_cast (show X₀ ≤ p by omega)))
  have hb_log (u : ℕ) (hu : z u ≤ 3 * (X : ℝ)) :
      b * Real.log (z u) ≤ β * Real.log (X : ℝ) := by
    change b * Real.log 3 / (β - b) ≤ Real.log (X : ℝ) at hlog
    have h := (div_le_iff₀ (sub_pos.mpr hbβ)).mp hlog
    have hh := Real.log_le_log (zero_lt_one.trans (hz.2.1 u)) hu
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) hX0.ne'] at hh
    nlinarith only [h, mul_le_mul_of_nonneg_left hh hb0.le]
  have hcrit (u v : ℕ) (huv : u < v) (hu : U ≤ u) (hp : z u ≤ 3 * (X : ℝ))
      (hs : caSlope k α a u ≤ caSlope k α a v) :
      z v - z u ≤ β * (((v - u : ℕ) : ℝ) + 1) * Real.log (X : ℝ) := by
    have h := hU u hu v huv hs
    rw [show 1 - α + (b - (1 - α)) = b by ring] at h
    have hh := (div_le_iff₀ (Real.log_pos (hz.2.1 u))).mp h
    have hh' := mul_le_mul_of_nonneg_left (hb_log u hp)
      (show 0 ≤ (((v - u : ℕ) : ℝ) + 1) by positivity)
    linarith only [hh, hh', show (b * (((v - u : ℕ) : ℝ) + 1)) * Real.log (z u) =
      (((v - u : ℕ) : ℝ) + 1) * (b * Real.log (z u)) by ring,
      show (β * (((v - u : ℕ) : ℝ) + 1)) * Real.log (X : ℝ) =
        (((v - u : ℕ) : ℝ) + 1) * (β * Real.log (X : ℝ)) by ring]
  have hdisti' : |z i - (n : ℝ)| ≤ w * Real.log (X : ℝ) := by
    rw [he, abs_of_pos (sub_pos.mpr hpC.2.1)]
    exact hpC.2.2
  have hlocal (j : ℕ) (hj : |z j - z i| ≤ β * (((max i j - min i j : ℕ) : ℝ) + 1) * Real.log (X : ℝ))
      (hQ : max i j - min i j ≤ Q) :
      |z j - (n : ℝ)| ≤ T * Real.log (X : ℝ) := by
    have hQ' : ((max i j - min i j : ℕ) : ℝ) ≤ Q := by exact_mod_cast hQ
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hQ' (le_refl (1 : ℝ)))
      hb.le) hL.le
    calc
      _ = |(z j - z i) + (z i - (n : ℝ))| := by rw [sub_add_sub_cancel]
      _ ≤ _ := abs_add_le _ _
      _ ≤ β * ((Q : ℝ) + 1) * Real.log (X : ℝ) + w * Real.log (X : ℝ) :=
        add_le_add (hj.trans h) hdisti'
      _ ≤ _ := by dsimp [T]; nlinarith only [mul_nonneg (hw.trans hwH).le hL.le]
  refine ⟨i, p, hp', ⟨?_, ?_⟩, hp, hbX⟩
  · intro j hji hQ
    by_contra! h
    have hUj := hI i ((le_max_right U I).trans hiA) j hji h.le
    have hZj : z j ≤ 3 * (X : ℝ) := (hz.1 hji.le).trans (he ▸ hbX)
    have hwidth := hcrit j i hji hUj hZj h.le
    have hA' : |z j - z i| ≤ β * (((max i j - min i j : ℕ) : ℝ) + 1) * Real.log (X : ℝ) := by
      rwa [abs_of_nonpos (sub_nonpos.mpr (hz.1 hji.le)), neg_sub, max_eq_left hji.le, min_eq_right hji.le]
    exact protected_prime_start_excludes_reversal (right := false) ha hz hb hw hwH hX2 hRn hclean
      hstart hp he hji hdisti (hlocal j hA' (by rw [max_eq_left hji.le, min_eq_right hji.le]; omega)) hA'
  · intro j hij hQ
    by_contra! h
    have hwidth := hcrit i j hij ((le_max_left U I).trans hiA) (he ▸ hbX) h.le
    have hA' : |z j - z i| ≤ β * (((max i j - min i j : ℕ) : ℝ) + 1) * Real.log (X : ℝ) := by
      rwa [abs_of_nonneg (sub_nonneg.mpr (hz.1 hij.le)), max_eq_right hij.le, min_eq_left hij.le]
    exact protected_prime_start_excludes_reversal (right := true) ha hz hb hw hwH hX2 hRn hclean
      hstart hp he hij hdisti (hlocal j hA' (by rw [max_eq_right hij.le, min_eq_left hij.le]; omega)) hA'

theorem ca_uniformlyLocallyOrdered_of_primeEnvelope {a : ℕ → ℕ} {z : ℕ → ℝ}
    {k : ℕ} {α γ β : ℝ} (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hk : 0 < k) (hα : 0 < α) (hα' : α < 1)
    (hβ : 1 - α < β) (hEnvelope : UniformPrimeEnvelope β) :
    UniformlyLocallyOrdered (caSlope k α a) (PrimeEdge k α a) := by
  classical
  obtain ⟨w, H, d, hw, hwH, hd, henv⟩ := hEnvelope
  let C := 16 * (w + 2)
  have hC : 0 < C := by dsimp [C]; positivity
  let Y (N : ℕ) := ⌊z N / (4 : ℝ)⌋₊
  have hzTop : Tendsto z atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_logThreshold_atTop hsc)).congr
      (fun i => Real.exp_log (zero_lt_one.trans (hz.2.1 i)))
  have htY : Tendsto Y atTop atTop := by
    refine tendsto_atTop.2 fun U => ?_
    have h := hzTop.eventually_ge_atTop (4 * (U : ℝ))
    filter_upwards [h] with N hN
    by_cases hU : U = 0
    · simp [hU]
    · apply (Nat.le_floor_iff' hU).mpr
      exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr (by simpa only [mul_comm] using hN)
  have hscale := ca_threshold_index_asymptotic_of_threshold_scales hz.2.1 hsc
  have hlogY := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp htY)
  refine ⟨(d / 2) / C, by positivity, fun Q => ?_⟩
  let q (i : ℕ) := PrimeEdge k α a i ∧ LocalSlopeOrder (caSlope k α a) Q i
  obtain ⟨T, hT, hlocal⟩ := dyadic_protected_start_gives_local_edge ha hz hsc hk hα hα' hβ hw hwH Q
  have hclean := clean_protected_starts_positive hT hd (henv T)
  filter_upwards [htY.eventually hlocal, htY.eventually hclean, htY.eventually (eventually_ge_atTop 2),
    hlogY.eventually_ge_atTop 1,
    hscale.eventually (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)),
    eventually_ge_atTop (1 : ℕ)] with N hlocal hclean hY hlog hscale hN
  let X := Y N
  let B := ⌈w * Real.log (X : ℝ)⌉₊
  let G := dyadicGoodStarts (fun n => ProtectedPrimeStart β w H T X n ∧ CleanGuard T X n) X
  let F := (Finset.range N).filter q
  have hX2 : 2 ≤ X := hY
  have hX0 : 0 < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hX1 : 1 ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hL : 0 < Real.log (X : ℝ) := by
    exact Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  change 1 ≤ Real.log (X : ℝ) at hlog
  have hZ4 : 4 * (X : ℝ) ≤ z N := by
    have h := Nat.floor_le (div_nonneg (zero_lt_one.trans (hz.2.1 N)).le (by norm_num : (0 : ℝ) ≤ 4))
    change (X : ℝ) ≤ z N / 4 at h
    linarith only [(le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mp h]
  have hZ8 : z N ≤ 8 * (X : ℝ) := by
    have h := Nat.lt_floor_add_one (z N / 4)
    change z N / 4 < (X : ℝ) + 1 at h
    linarith only [(div_lt_iff₀ (by norm_num : (0 : ℝ) < 4)).mp h, hX1]
  have hzLn := Real.log_pos (hz.2.1 N)
  have hLz := Real.log_le_log hX0 (show (X : ℝ) ≤ z N by linarith only [hZ4, hX0])
  have hBN : ((B + 1 : ℕ) : ℝ) * (N : ℝ) ≤ C * X := by
    have hB := Nat.ceil_lt_add_one (mul_nonneg hw.le hL.le)
    change (B : ℝ) < w * Real.log (X : ℝ) + 1 at hB
    have hB' : ((B + 1 : ℕ) : ℝ) ≤ (w + 2) * Real.log (X : ℝ) := by
      push_cast
      nlinarith only [hB, hlog]
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    change 1 / 2 < (z N / Real.log (z N)) / (N : ℝ) at hscale
    have hNZ := (lt_div_iff₀ hzLn).mp ((lt_div_iff₀ hN0).mp hscale)
    have hNX : (N : ℝ) * Real.log (X : ℝ) ≤ 16 * (X : ℝ) := by
      nlinarith only [hZ8, hNZ, mul_le_mul_of_nonneg_left hLz hN0.le]
    calc
      _ ≤ ((w + 2) * Real.log (X : ℝ)) * N := mul_le_mul_of_nonneg_right hB' hN0.le
      _ = (w + 2) * ((N : ℝ) * Real.log (X : ℝ)) := by ring
      _ ≤ _ := by dsimp [C]; nlinarith only [mul_le_mul_of_nonneg_left hNX (show 0 ≤ w + 2 by positivity)]
  have hex (n : ℕ) (hn : n ∈ G) : ∃ i, i ∈ F ∧ (n : ℝ) ≤ z i ∧ z i ≤ (n : ℝ) + B := by
    obtain ⟨hIoc, hGood, hClean⟩ := mem_dyadicGoodStarts.mp hn
    obtain ⟨i, p, hp, horder, hcentre, h3⟩ := hlocal n hIoc hGood hClean
    have he := threshold_eq_prime_of_freshPrimeEdge ha hz hp.1
    have hiN : i < N := by
      by_contra! h
      have hh := hz.1 h
      rw [he] at hh
      linarith only [hh, h3, hZ4, hX0]
    have hp' := (mem_centrePrimes (show 1 ≤ X by omega)).mp hcentre
    have hb := hp'.2.2.trans (Nat.le_ceil (w * Real.log (X : ℝ)))
    have hprimeEdge : PrimeEdge k α a i :=
      ⟨(secant_pos (caX_strictMono ha hα) (caY_strictMono ha hk) (Nat.lt_succ_self i)).le, p, hp.1⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiN, hprimeEdge, horder⟩,
      by rw [he]; exact hp'.2.1.le, by rw [he]; linarith only [hb]⟩
  let f (n : ℕ) := if hn : n ∈ G then Classical.choose (hex n hn) else 0
  have hf (n : ℕ) (hn : n ∈ G) : f n ∈ F ∧ (n : ℝ) ≤ z (f n) ∧ z (f n) ≤ (n : ℝ) + B := by
    simpa only [f, dite_eq_left hn] using Classical.choose_spec (hex n hn)
  have hcount : (G.card : ℝ) ≤ ((B + 1 : ℕ) : ℝ) * F.card := by
    have hMaps : G.image f ⊆ F := by
      intro i hi
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hi
      exact (hf n hn).1
    rw [Finset.card_eq_sum_card_image f G, Nat.cast_sum]
    calc
      _ ≤ ∑ _ ∈ G.image f, ((B + 1 : ℕ) : ℝ) := by
        apply Finset.sum_le_sum
        intro i _
        let j := ⌊z i⌋₊
        have hSub : G.filter (fun n => f n = i) ⊆ Finset.Icc (j - B) j := by
          intro n hn
          obtain ⟨hnG, he⟩ := Finset.mem_filter.mp hn
          have hh := (hf n hnG).2
          rw [he] at hh
          have hl : n ≤ j := (Nat.le_floor_iff (zero_lt_one.trans (hz.2.1 i)).le).mpr hh.1
          have hr : j ≤ n + B := by
            have hh' : z i ≤ ((n + B : ℕ) : ℝ) := by push_cast; exact hh.2
            simpa only [Nat.floor_natCast] using Nat.floor_mono hh'
          exact Finset.mem_Icc.mpr ⟨by omega, hl⟩
        have h := Finset.card_le_card hSub
        rw [Nat.card_Icc] at h
        exact_mod_cast h.trans (show j + 1 - (j - B) ≤ B + 1 by omega)
      _ = ((B + 1 : ℕ) : ℝ) * (G.image f).card := by simp [nsmul_eq_mul, add_mul, mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card hMaps) (by positivity)
  have hG : (d / 2) * X ≤ (G.card : ℝ) := by
    change d / 2 ≤ (G.card : ℝ) / (X : ℝ) at hclean
    exact (le_div_iff₀ hX0).mp hclean
  have hbound : ((B + 1 : ℕ) : ℝ) * (((d / 2) / C) * N) ≤ ((B + 1 : ℕ) : ℝ) * F.card := calc
    _ = ((d / 2) / C) * (((B + 1 : ℕ) : ℝ) * N) := by ring
    _ ≤ ((d / 2) / C) * (C * X) := mul_le_mul_of_nonneg_left hBN (by positivity)
    _ = (d / 2) * X := by field_simp [hC.ne']
    _ ≤ G.card := hG
    _ ≤ _ := hcount
  have heq : prefixCount q N = F.card := by
    unfold prefixCount
    congr 1
    ext i
    simp [F]
  change ((d / 2) / C) * (N : ℝ) ≤ (prefixCount q N : ℝ)
  rw [heq]
  exact le_of_mul_le_mul_left hbound (by positivity)

theorem ca_jump_frequencies_above_three_quarters_of_guardMomentSieve
    {a c : ℕ → ℕ} {z : ℕ → ℝ} {k B : ℕ} {α γ : ℝ}
    (ha : CATailEnumeration a) (hc : CAContactIndices k α a c)
    (hz : SharedThresholdCoordinates a z) (hsc : CAThresholdScales a z γ)
    (hB : ClassicalCAMaxMultiplicityBound B) (hPNT : PrimeCountingAsymptotic)
    (hk : 1 ≤ k) (hα : 3 / 4 < α) (hα' : α < 1)
    (hfourth : FourthMomentSieve) (hGuard : GuardMomentSieve) (hwin : MastrostefanoInput) :
    PositiveLowerFrequency (fun i => Contact k α (a i)) ∧
      PositiveLowerFrequency (fun j => faceLength c j = 1 ∧ Nat.Prime (a (c (j + 1)) / a (c j))) ∧
      ∀ M, PositiveLowerFrequency (fun j => M ≤ omega (a (c (j + 1)) / a (c j))) := by
  have hα₀ : 0 < α := by linarith only [hα]
  have hδ : 0 < 1 - α := sub_pos.mpr hα'
  obtain ⟨hdensity, hjumps⟩ := ca_density_and_large_jumps_above_three_quarters_of_fourthMomentSieve
    ha hc hz hsc hB hPNT hk hα hα' hfourth hwin
  obtain ⟨β, hβ, hβ'⟩ := exists_between (show 1 - α < 1 / 4 by linarith only [hα])
  have hlocal := ca_uniformlyLocallyOrdered_of_primeEnvelope (k := k) ha hz hsc (by omega) hα₀ hα' hβ
    (uniformPrimeEnvelope_of_guardMomentSieve (hδ.trans hβ) hβ' hGuard)
  obtain ⟨C, K, hC, hC', hK, hm⟩ := hfourth (1 / (1 - α))
    ((lt_div_iff₀ hδ).mpr (by linarith only [hα]))
  have hδC : 1 - α < 1 / C := (lt_div_iff₀ hC).mpr
    (by simpa only [mul_comm] using (lt_div_iff₀ hδ).mp hC')
  obtain ⟨η, hη, hη'⟩ := exists_between hδC
  refine ⟨hdensity, ca_one_prime_zero_skip_of_threshold_inputs hα₀ hα' ha hc hz hη ?_ ?_ ?_ hlocal, hjumps⟩
  · exact ca_threshold_reversal_bound ha hz hsc (by omega) hα₀ hα'
  · exact ca_crowdedWindowsRare_of_unweighted_majorant ha hz hsc hB hPNT (hδ.trans hη) hC
      (by simpa only [mul_comm] using (lt_div_iff₀ hC).mp hη') hK hm
  · exact ca_reversal_endpoints_located ha hz hsc (by omega) hα₀

end

end CAFrequency
