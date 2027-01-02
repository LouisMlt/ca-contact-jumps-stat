module

public import CAFrequency.CAReversal
public import CAFrequency.CAClusterStatistics
public import CAFrequency.PrimeMoments
public import CAFrequency.PrimeWindowAsymptotics

@[expose] public section

open Filter Set FixedLevelFaithful
open scoped BigOperators Topology

namespace CAFrequency

noncomputable section

/-- Prefix lengths count ordinary primes; the interval includes its anchor. -/
def CrowdedPrime (η : ℝ) (ell p : ℕ) : Prop :=
  p.Prime ∧ ell + 1 ≤ (primeLogWindow (η * ell) p).card

def crowdedPrimeAnchors (S : Finset ℕ) (η : ℝ) (ell : ℕ) : Finset ℕ := by
  classical
  exact S.filter (CrowdedPrime η ell)

private theorem floor_log_fraction_bound {η θ : ℝ} (hη : 0 < η) (hηθ : η < θ) (ell : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ p : ℕ, 1 ≤ p → p ≤ 2 * X →
      logarithmicPrimeWindowLength (η * ell) p ≤ logarithmicPrimeWindowLength (θ * ell) X := by
  have hdiv : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hdiv.eventually_ge_atTop (η * Real.log 2 / (θ - η)),
    eventually_ge_atTop (1 : ℕ)] with X hX hX1 p hp hpX
  have hXp : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hX' := (div_le_iff₀ (sub_pos.mpr hηθ)).mp hX
  have h := Real.log_le_log hp0 (show (p : ℝ) ≤ (2 : ℝ) * (X : ℝ) by exact_mod_cast hpX)
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hXp.ne'] at h
  have hb : η * Real.log (p : ℝ) ≤ θ * Real.log (X : ℝ) := by
    nlinarith only [mul_le_mul_of_nonneg_left h hη.le, hX']
  apply Nat.floor_mono
  nlinarith only [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) ell)]

private theorem floor_log_sum_le (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ⌊u⌋₊ + ⌊v⌋₊ ≤ ⌊u + v⌋₊ := by
  apply (Nat.le_floor_iff (add_nonneg hu hv)).mpr
  push_cast
  exact add_le_add (Nat.floor_le hu) (Nat.floor_le hv)

/-- A sufficiently long low-gap block can occur at arbitrarily few prime
anchors in each late dyadic interval. The moment input is taken at a fixed width. -/
theorem dyadic_crowded_prime_anchors_of_majorant {η c K : ℝ} (hη : 0 < η) (hc : 0 < c)
    (hηc : c * η < 1) (hK : 0 ≤ K) (hm : UnweightedMajorantMoment c K)
    {e : ℝ} (he : 0 < e) :
    ∃ ell : ℕ, 0 < ell ∧ ∀ᶠ X : ℕ in atTop,
      ((crowdedPrimeAnchors (Finset.Ioc X (2 * X)) η ell).card : ℝ) ≤
        e * ((X : ℝ) / Real.log (X : ℝ)) := by
  classical
  let θ := (η + 1 / c) / 2
  have hη' : η < 1 / c := (lt_div_iff₀ hc).mpr (by simpa only [mul_comm] using hηc)
  have hηθ : η < θ := by dsimp [θ]; linarith
  have hθ : 0 < θ := hη.trans hηθ
  have hθc : θ < 1 / c := by dsimp [θ]; linarith
  have hcθ : c < 1 / θ := (lt_div_iff₀ hθ).mpr
    (by simpa only [mul_comm] using (lt_div_iff₀ hc).mp hθc)
  let r := (c + 1 / θ) / 2
  have hrc : c < r := by dsimp [r]; linarith
  have hrθ : r < 1 / θ := by dsimp [r]; linarith
  have hrθ' : r * θ < 1 := (lt_div_iff₀ hθ).mp hrθ
  obtain ⟨C, hC, htail⟩ := upper_tail_first_moment_of_unweighted_majorant hc.le hrc hK hm
  let pad : ℝ := (8 * C) / e
  have hpad : 0 < pad := by dsimp [pad]; positivity
  obtain ⟨ell, hell⟩ := exists_nat_gt (max 1 ((pad * r) / (1 - r * θ)))
  have he0 : 0 < ell := by
    have := (le_max_left 1 ((pad * r) / (1 - r * θ))).trans_lt hell
    exact_mod_cast (show (0 : ℝ) < ell by linarith)
  let t := pad + θ * ell
  have ht : 0 < t := by dsimp [t]; positivity
  have hmcount : r * t ≤ ((ell + 1 : ℕ) : ℝ) := by
    have h := (div_lt_iff₀ (sub_pos.mpr hrθ')).mp
      ((le_max_right 1 _).trans_lt hell)
    dsimp [t]
    push_cast
    nlinarith only [h]
  let L (X : ℕ) := logarithmicPrimeWindowLength pad X
  have hlog : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun X : ℕ => Real.log (X : ℝ) ^ 2 / (X : ℝ)) atTop (𝓝 0) := by
    simpa only [one_mul, zero_add, add_zero, Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
  have hLratio := logarithmicPrimeWindowLength_asymptotic hpad.le
  refine ⟨ell, he0, ?_⟩
  filter_upwards [htail t ht, floor_log_fraction_bound hη hηθ ell,
    hLratio.eventually (Ioi_mem_nhds (show pad / 2 < pad by linarith)),
    hsmall.eventually (Iio_mem_nhds (show 0 < e / (2 * pad) by positivity)),
    eventually_ge_atTop (2 : ℕ)] with X hTail hw₀ hL hstrip hX
  have hXp : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hlogX := Real.log_pos (by exact_mod_cast (show 1 < X by omega) : 1 < (X : ℝ))
  let A := crowdedPrimeAnchors (Finset.Ioc X (2 * X)) η ell
  let G := A.filter (fun p => X + L X < p)
  let w₀ := logarithmicPrimeWindowLength (θ * ell) X
  let w := logarithmicPrimeWindowLength t X
  have hsum : L X + w₀ ≤ w := floor_log_sum_le _ _
    (mul_nonneg hpad.le hlogX.le) (mul_nonneg (by positivity) hlogX.le) |>.trans_eq
      (by dsimp [w, logarithmicPrimeWindowLength, t]; rw [add_mul])
  have hG : ∀ p ∈ G, X + L X < p ∧ p ≤ 2 * X ∧ p.Prime ∧
      ell + 1 ≤ ((Finset.Icc p (p + w₀)).filter Nat.Prime).card := by
    intro p hp
    obtain ⟨hpa, hleft⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpx, hpP, hpc⟩ := Finset.mem_filter.mp hpa
    have hR := (Finset.mem_Ioc.mp hpx).2
    have hfloor := hw₀ p (by have := (Finset.mem_Ioc.mp hpx).1; omega) hR
    have hi : primeLogWindow (η * ell) p ⊆ (Finset.Icc p (p + w₀)).filter Nat.Prime := by
      intro q hq
      obtain ⟨hqw, hqp⟩ := Finset.mem_filter.mp hq
      obtain ⟨hpq, hqq⟩ := Finset.mem_Icc.mp hqw
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
        ⟨hpq, hqq.trans (Nat.add_le_add_left hfloor p)⟩, hqp⟩
    exact ⟨hleft, hR, hpP, hpc.trans (Finset.card_le_card hi)⟩
  have hgcount := prime_anchor_pairs_bound G X (L X) w₀ w (ell + 1) hsum hG
  have hgcount' : (L X : ℝ) * G.card ≤ C * X := by
    have h : (L X : ℝ) * G.card ≤ ∑ n ∈ Finset.Ioc X (2 * X),
        ((if ell + 1 ≤ ((Finset.Ioc n (n + w)).filter Nat.Prime).card then
          ((Finset.Ioc n (n + w)).filter Nat.Prime).card else 0 : ℕ) : ℝ) := by
      exact_mod_cast hgcount
    apply h.trans
    have hb := (div_le_iff₀ hXp).mp hTail
    refine le_trans (Finset.sum_le_sum (fun n _ => ?_)) hb
    by_cases hn : ell + 1 ≤ ((Finset.Ioc n (n + w)).filter Nat.Prime).card
    · have hCN : ((ell + 1 : ℕ) : ℝ) ≤ shiftedPrimeCount t X n := by
        change ((ell + 1 : ℕ) : ℝ) ≤ (((Finset.Ioc n (n + w)).filter Nat.Prime).card : ℝ)
        exact_mod_cast hn
      rw [ite_eq_left hn, ite_eq_left (hmcount.trans hCN)]
      rfl
    · rw [ite_eq_right hn, Nat.cast_zero]
      exact ite_nonneg (Nat.cast_nonneg _) le_rfl
  have hGbound : (G.card : ℝ) ≤ (e / 4) * ((X : ℝ) / Real.log (X : ℝ)) := by
    change pad / 2 < (L X : ℝ) / Real.log (X : ℝ) at hL
    have hL' := (lt_div_iff₀ hlogX).mp hL
    have h := (mul_le_mul_of_nonneg_right hL'.le (Nat.cast_nonneg (α := ℝ) G.card)).trans hgcount'
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hlogX).mpr
    have hpadC : (pad / 2) * (e / 4) = C := by dsimp [pad]; field_simp [he.ne']; ring
    apply le_of_mul_le_mul_left _ (show 0 < pad / 2 by positivity)
    calc
      _ = (pad / 2 * Real.log (X : ℝ)) * G.card := by ring
      _ ≤ C * X := h
      _ = _ := by rw [← mul_assoc, hpadC]
  have hAbound : A.card ≤ G.card + L X := by
    have hs : A \ G ⊆ Finset.Ioc X (X + L X) := by
      intro p hp
      obtain ⟨hpA, hpG⟩ := Finset.mem_sdiff.mp hp
      exact Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp (Finset.mem_filter.mp hpA).1).1,
        le_of_not_gt (fun h => hpG (Finset.mem_filter.mpr ⟨hpA, h⟩))⟩
    have hh := Finset.card_le_card hs
    have hsub : G ⊆ A := Finset.filter_subset _ _
    have hcard : G.card ≤ A.card := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset hsub, Nat.card_Ioc, Nat.add_sub_cancel_left] at hh
    omega
  have hLbound : (L X : ℝ) ≤ (e / 2) * ((X : ℝ) / Real.log (X : ℝ)) := by
    have hlf := Nat.floor_le (mul_nonneg hpad.le hlogX.le)
    change (L X : ℝ) ≤ pad * Real.log (X : ℝ) at hlf
    have hh := (div_lt_iff₀ hXp).mp hstrip
    have hb := mul_le_mul_of_nonneg_left hh.le hpad.le
    have hEq : pad * (e / (2 * pad) * (X : ℝ)) = e / 2 * X := by field_simp [hpad.ne']
    rw [hEq] at hb
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hlogX).mpr
    nlinarith only [hb, mul_le_mul_of_nonneg_right hlf hlogX.le]
  have hCast : (A.card : ℝ) ≤ (G.card : ℝ) + (L X : ℝ) := by exact_mod_cast hAbound
  change (A.card : ℝ) ≤ _
  nlinarith only [hCast, hGbound, hLbound, mul_nonneg he.le (div_nonneg hXp.le hlogX.le)]

private theorem half_cutoff_scale :
    ∀ᶠ X : ℕ in atTop, ((X / 2 : ℕ) : ℝ) / Real.log ((X / 2 : ℕ) : ℝ) ≤
      (3 / 4) * ((X : ℝ) / Real.log (X : ℝ)) := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [ht.eventually_ge_atTop (3 * Real.log 3), eventually_ge_atTop (6 : ℕ)] with X hX hn
  let Y := X / 2
  have hy : 2 ≤ Y := by dsimp [Y]; omega
  have hY₁ : (1 : ℝ) < Y := by exact_mod_cast (show 1 < Y by omega)
  have hX₁ : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  have hlarge : (X : ℝ) / 3 ≤ Y := by
    have hh : X ≤ 3 * Y := by dsimp [Y]; omega
    exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr (by exact_mod_cast (show X ≤ Y * 3 by omega))
  have hlog := Real.log_le_log (show 0 < (X : ℝ) / 3 by positivity) hlarge
  rw [Real.log_div (zero_lt_one.trans hX₁).ne' (by norm_num : (3 : ℝ) ≠ 0)] at hlog
  have hxy : (Y : ℝ) ≤ (X : ℝ) / 2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    exact_mod_cast Nat.div_mul_le_self X 2
  have hL : (2 / 3) * Real.log (X : ℝ) ≤ Real.log (Y : ℝ) := by
    change 3 * Real.log 3 ≤ Real.log (X : ℝ) at hX
    linarith only [hlog, hX]
  change (Y : ℝ) / Real.log (Y : ℝ) ≤ (3 / 4) * ((X : ℝ) / Real.log (X : ℝ))
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (Real.log_pos hY₁) (Real.log_pos hX₁)).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hxy (Real.log_pos hX₁).le,
    mul_le_mul_of_nonneg_left hL (show 0 ≤ (3 / 4 : ℝ) * (X : ℝ) by positivity)]

/-- A dyadic upper bound with a common constant gives an upper bound on
all late prefixes. The iteration uses a fixed number of dyadic scales. -/
theorem crowded_prime_prefix_of_dyadic {η e : ℝ} {ell : ℕ} (he : 0 < e)
    (hPNT : PrimeCountingAsymptotic) (hdy : ∀ᶠ X : ℕ in atTop,
      ((crowdedPrimeAnchors (Finset.Ioc X (2 * X)) η ell).card : ℝ) ≤ e * ((X : ℝ) / Real.log (X : ℝ))) :
    ∀ᶠ X : ℕ in atTop, ((crowdedPrimeAnchors (Finset.range (X + 1)) η ell).card : ℝ) ≤
      5 * e * ((X : ℝ) / Real.log (X : ℝ)) := by
  classical
  let A (X : ℕ) := crowdedPrimeAnchors (Finset.range (X + 1)) η ell
  let D (X : ℕ) := crowdedPrimeAnchors (Finset.Ioc X (2 * X)) η ell
  let B (X : ℕ) := (X : ℝ) / Real.log (X : ℝ)
  let r : ℝ := 3 / 4
  have hr0 : 0 < r := by norm_num [r]
  have hr1 : r < 1 := by norm_num [r]
  have hmono (X : ℕ) : (A X).card ≤ (primesAtMost X).card := Finset.card_le_card (by
    intro p hp
    obtain ⟨hl, hpP, _⟩ := Finset.mem_filter.mp (show p ∈ (Finset.range (X + 1)).filter (CrowdedPrime η ell) from hp)
    exact Finset.mem_filter.mpr ⟨hl, hpP⟩)
  have hsum (X : ℕ) : (A X).card ≤ (A (X / 2)).card + (D (X / 2)).card + 1 := by
    have hs : A X ⊆ A (X / 2) ∪ D (X / 2) ∪ {X} := by
      intro p hp
      obtain ⟨hl, hq⟩ := Finset.mem_filter.mp (show p ∈ (Finset.range (X + 1)).filter (CrowdedPrime η ell) from hp)
      have h := Finset.mem_range.mp hl
      by_cases hl' : p ≤ X / 2
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq⟩))
      by_cases hr' : p ≤ 2 * (X / 2)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, hr'⟩, hq⟩))
      exact Finset.mem_union_right _ (Finset.mem_singleton.mpr (by omega))
    have hh := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
    rw [Finset.card_singleton] at hh
    exact hh.trans (Nat.add_le_add_right (Finset.card_union_le _ _) 1)
  have hbase : ∀ᶠ X : ℕ in atTop, ((A X).card : ℝ) ≤ (4 * e + 2 * r ^ 0) * B X := by
    filter_upwards [hPNT.eventually (Iio_mem_nhds (show (1 : ℝ) < 2 by norm_num)),
      eventually_ge_atTop (2 : ℕ)] with X hX h2
    have hX₁ : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
    have hX0 := zero_lt_one.trans hX₁
    have hlog := Real.log_pos hX₁
    have hh := (div_lt_iff₀ hX0).mp hX
    have hb : ((primesAtMost X).card : ℝ) ≤ 2 * B X := by
      dsimp [B]
      rw [← mul_div_assoc]
      exact (le_div_iff₀ hlog).mpr hh.le
    exact (by exact_mod_cast hmono X : ((A X).card : ℝ) ≤ (primesAtMost X).card).trans
      (hb.trans (mul_le_mul_of_nonneg_right (by simp; linarith) (div_nonneg hX0.le hlog.le)))
  have ht : Tendsto (fun X : ℕ => X / 2) atTop atTop :=
    tendsto_atTop.2 (fun n => (eventually_ge_atTop (2 * n)).mono (fun i hi => by omega))
  have hu : ∀ᶠ X : ℕ in atTop, 1 ≤ (e / 4) * B X := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have h' : Tendsto (fun X : ℕ => Real.log (X : ℝ) / (X : ℝ)) atTop (𝓝 0) := by simpa only [Function.comp_def, one_mul, zero_add, add_zero, pow_one] using h
    filter_upwards [h'.eventually (Iio_mem_nhds (show (0 : ℝ) < e / 4 by positivity)),
      eventually_ge_atTop (2 : ℕ)] with X hX hX1
    have hX₁ : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
    have hh := (div_lt_iff₀ (zero_lt_one.trans hX₁)).mp hX
    change 1 ≤ (e / 4) * ((X : ℝ) / Real.log (X : ℝ))
    rw [← mul_div_assoc]
    exact (le_div_iff₀ (Real.log_pos hX₁)).mpr (by linarith only [hh])
  have hb (j : ℕ) : ∀ᶠ X : ℕ in atTop, ((A X).card : ℝ) ≤ (4 * e + 2 * r ^ j) * B X := by
    induction j with
    | zero => exact hbase
    | succ j ih =>
      filter_upwards [ht.eventually ih, ht.eventually hdy, hu, half_cutoff_scale] with X hi hd hp hx
      change ((A (X / 2)).card : ℝ) ≤ (4 * e + 2 * r ^ j) * B (X / 2) at hi
      change ((D (X / 2)).card : ℝ) ≤ e * B (X / 2) at hd
      change B (X / 2) ≤ r * B X at hx
      have hh : ((A X).card : ℝ) ≤ ((A (X / 2)).card : ℝ) + ((D (X / 2)).card : ℝ) + 1 := by
        exact_mod_cast hsum X
      calc
        _ ≤ (5 * e + 2 * r ^ j) * B (X / 2) + (e / 4) * B X := by
          nlinarith only [hh, hi, hd, hp]
        _ ≤ (5 * e + 2 * r ^ j) * (r * B X) + (e / 4) * B X :=
          add_le_add (mul_le_mul_of_nonneg_left hx (show 0 ≤ 5 * e + 2 * r ^ j by positivity)) le_rfl
        _ = _ := by dsimp [r]; rw [pow_succ]; ring
  have hzero := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul 2
  rw [mul_zero] at hzero
  obtain ⟨j, hj⟩ := eventually_atTop.mp (hzero.eventually (Iio_mem_nhds he))
  filter_upwards [hb j, eventually_ge_atTop (2 : ℕ)] with X hX hX1
  change ∀ n ≥ j, 2 * r ^ n < e at hj
  have hj' := hj j le_rfl
  change ((A X).card : ℝ) ≤ 5 * e * B X
  have hXp : (1 : ℝ) < X := by exact_mod_cast (show 1 < X by omega)
  exact hX.trans (mul_le_mul_of_nonneg_right (by linarith only [hj'])
    (div_nonneg (zero_lt_one.trans hXp).le (Real.log_pos hXp).le))

private theorem threshold_displacement_le_logEnd_mass {z : ℕ → ℝ} (hzM : Monotone z)
    (hz : ∀ i, 1 < z i) (i ell : ℕ) :
    z (i + ell) - z i ≤ Real.log (z (i + ell)) * intervalMass (thresholdGaps z) i (i + ell) := by
  let v := i + ell
  have he : z v - z i = ∑ j ∈ Finset.Ico i v, (z (j + 1) - z j) := by
    induction ell with
    | zero => simp [v]
    | succ ell ih =>
      change z (i + ell + 1) - z i = ∑ j ∈ Finset.Ico i (i + ell + 1), (z (j + 1) - z j)
      rw [Finset.sum_Ico_succ_top (Nat.le_add_right i ell), ← ih]
      ring
  rw [show i + ell = v from rfl, he, intervalMass, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hlog := Real.log_pos (hz j)
  have hmono := Real.log_le_log (zero_lt_one.trans (hz j)) (hzM (Finset.mem_Ico.mp hj).2.le)
  calc
    _ = Real.log (z j) * thresholdGaps z j := by unfold thresholdGaps; field_simp [hlog.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_right hmono (thresholdGaps_nonneg hzM hz j)

private theorem crowdedPrime_of_crowded_simple_run {a : ℕ → ℕ} {z : ℕ → ℝ} {γ η θ : ℝ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z) (hsc : CAThresholdScales a z γ)
    (hη : 0 < η) (hηθ : η < θ) (ell : ℕ) :
    ∀ᶠ i in atTop, SimplePrimeRun a (ell + 1) i →
      intervalMass (thresholdGaps z) i (i + ell) < η * ell →
      CrowdedPrime θ ell ⌊z i⌋₊ := by
  classical
  have hηθ' : 1 < θ / η := (lt_div_iff₀ hη).mpr (by simpa only [one_mul] using hηθ)
  have hq := (tendsto_logThreshold_offset_sub hsc ell).eventually
    (Iio_mem_nhds (show (0 : ℝ) < θ / η - 1 by linarith))
  filter_upwards [hq, (tendsto_logThreshold_atTop hsc).eventually_ge_atTop 1] with i hi hlogi hrun hmass
  change 1 ≤ Real.log (z i) at hlogi
  have hlogi' := Real.log_pos (hz.2.1 i)
  have htlog : Real.log (z (i + ell)) ≤ (θ / η) * Real.log (z i) := by
    change Real.log (z (i + ell)) - Real.log (z i) < θ / η - 1 at hi
    have h := mul_le_mul_of_nonneg_left hlogi (sub_nonneg.mpr hηθ'.le)
    nlinarith only [hi, h]
  have hwidth := threshold_displacement_le_logEnd_mass hz.1 hz.2.1 i ell
  have hb : z (i + ell) - z i ≤ θ * ell * Real.log (z i) := by
    calc
      _ ≤ Real.log (z (i + ell)) * (η * ell) :=
        hwidth.trans (mul_le_mul_of_nonneg_left hmass.le (Real.log_pos (hz.2.1 (i + ell))).le)
      _ ≤ ((θ / η) * Real.log (z i)) * (η * ell) :=
        mul_le_mul_of_nonneg_right htlog (by positivity)
      _ = _ := by field_simp [hη.ne']
  choose p hp using (fun j : Fin (ell + 1) => hrun j j.isLt)
  have hθ := hη.trans hηθ
  let q (j : ℕ) := if hj : j < ell + 1 then p ⟨j, hj⟩ else 0
  have hq (j : ℕ) (hj : j < ell + 1) : FreshPrimeEdge a (i + j) (q j) := by
    simpa only [q, dite_eq_left hj] using (hp ⟨j, hj⟩).1
  obtain ⟨b, hbpr, _⟩ := thresholdGaps_eq_normalizedPrimeGap_of_freshPrimeRun ha hz (Nat.succ_pos ell) hq
  have h0 := hbpr 0 (Nat.succ_pos ell)
  rw [Nat.add_zero, Nat.add_zero] at h0
  have hLast := hbpr ell (Nat.lt_succ_self _)
  let f (j : ℕ) := primeAt (b + j)
  have hmono : StrictMono f := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).comp
    (fun _ _ h => Nat.add_lt_add_left h b)
  have hpf (j : ℕ) : (f j).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  rw [h0, Nat.floor_natCast]
  refine ⟨hpf 0, ?_⟩
  have hle : f ell - f 0 ≤ logarithmicPrimeWindowLength (θ * ell) (f 0) := by
    have hl := hmono.monotone (Nat.zero_le ell)
    apply (Nat.le_floor_iff (mul_nonneg (by positivity) (Real.log_nonneg
      (by exact_mod_cast (hpf 0).one_lt.le)))).mpr
    rw [Nat.cast_sub hl]
    rwa [h0, hLast] at hb
  have hmap : ∀ j ∈ Finset.range (ell + 1), f j ∈ primeLogWindow (θ * ell) (f 0) := by
    intro j hj
    have hj' : j ≤ ell := by have := Finset.mem_range.mp hj; omega
    have hR := hmono.monotone hj'
    have hL := hmono.monotone (Nat.zero_le j)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hL, by
      change f j ≤ f 0 + logarithmicPrimeWindowLength (θ * ell) (f 0)
      omega⟩, hpf j⟩
  exact (Finset.card_range _).symm.trans_le
    (Finset.card_le_card_of_injOn f hmap hmono.injective.injOn)

private theorem ca_ceiling_threshold_counting_bound {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ}
    (hz : SharedThresholdCoordinates a z) (hsc : CAThresholdScales a z γ) :
    ∀ᶠ N in atTop, (⌈z N⌉₊ : ℝ) / Real.log (⌈z N⌉₊ : ℝ) ≤ 4 * (N : ℝ) := by
  have h := ca_threshold_index_asymptotic_of_threshold_scales hz.2.1 hsc
  filter_upwards [h.eventually (Iio_mem_nhds (show (1 : ℝ) < 2 by norm_num)),
    eventually_ge_atTop (1 : ℕ)] with N hN hN1
  have hz1 := hz.2.1 N
  have he : z N ≤ (⌈z N⌉₊ : ℝ) := Nat.le_ceil _
  have hlog := Real.log_pos hz1
  have hlog' := Real.log_le_log (zero_lt_one.trans hz1) he
  have hX : (⌈z N⌉₊ : ℝ) ≤ 2 * z N := by
    have h := Nat.ceil_lt_add_one (zero_lt_one.trans hz1).le
    linarith only [h, hz1]
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN' := (div_lt_iff₀ hN0).mp hN
  calc
    _ ≤ (2 * z N) / Real.log (⌈z N⌉₊ : ℝ) := div_le_div_of_nonneg_right hX (hlog.trans_le hlog').le
    _ ≤ (2 * z N) / Real.log (z N) := div_le_div_of_nonneg_left (by positivity) hlog hlog'
    _ ≤ _ := by rw [mul_div_assoc]; linarith only [hN']

theorem ca_crowdedWindowsRare_of_unweighted_majorant {a : ℕ → ℕ} {z : ℕ → ℝ} {B : ℕ}
    {γ η c K : ℝ} (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hB : ClassicalCAMaxMultiplicityBound B)
    (hPNT : PrimeCountingAsymptotic) (hη : 0 < η) (hc : 0 < c) (hηc : c * η < 1)
    (hK : 0 ≤ K) (hm : UnweightedMajorantMoment c K) :
    CrowdedWindowsRare (thresholdGaps z) η := by
  classical
  intro ε hε
  let θ := (η + 1 / c) / 2
  have hη' : η < 1 / c := (lt_div_iff₀ hc).mpr (by simpa only [mul_comm] using hηc)
  have hηθ : η < θ := by dsimp [θ]; linarith
  have hθc : c * θ < 1 := by
    have hθ : θ < 1 / c := by dsimp [θ]; linarith
    have h := (lt_div_iff₀ hc).mp hθ
    simpa only [mul_comm] using h
  let e := ε / 80
  have he : 0 < e := by dsimp [e]; positivity
  obtain ⟨ell, hell, hdy⟩ := dyadic_crowded_prime_anchors_of_majorant (hη.trans hηθ)
    hc hθc hK hm he
  have hprimes := crowded_prime_prefix_of_dyadic he hPNT hdy
  obtain ⟨U, hU⟩ := eventually_atTop.1 (crowdedPrime_of_crowded_simple_run ha hz hsc hη hηθ ell)
  have hzTop : Tendsto z atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_logThreshold_atTop hsc)).congr
      (fun i => Real.exp_log (zero_lt_one.trans (hz.2.1 i)))
  have ht : Tendsto (fun N => ⌈z N⌉₊) atTop atTop := tendsto_atTop.2 fun U =>
    (hzTop.eventually_ge_atTop (U : ℝ)).mono fun N hN =>
      (Nat.le_ceil _).trans' hN |> Nat.cast_le.mp
  obtain ⟨U₁, hU₁⟩ := exists_nat_gt ((U : ℝ) / (ε / 4))
  refine ⟨ell, hell, ?_⟩
  filter_upwards [simplePrimeRun_prefix_count ha hz hB hsc (ell + 1) (ε / 4) (by positivity),
    ht.eventually hprimes, ca_ceiling_threshold_counting_bound hz hsc, eventually_ge_atTop U₁]
    with N hG hP hXN hN
  obtain ⟨G, hGsub, hrun, hbad⟩ := hG
  let P (i : ℕ) := intervalMass (thresholdGaps z) i (i + ell) < η * ell
  let T := (Finset.range N).filter P
  let S := (G.filter P).filter (fun i => U ≤ i)
  let X := ⌈z N⌉₊
  let A := crowdedPrimeAnchors (Finset.range (X + 1)) θ ell
  let f (i : ℕ) := ⌊z i⌋₊
  have hS (i : ℕ) (hi : i ∈ S) : i < N ∧ U ≤ i ∧ P i ∧ SimplePrimeRun a (ell + 1) i := by
    obtain ⟨hi, hU⟩ := Finset.mem_filter.mp hi
    obtain ⟨hi, hP⟩ := Finset.mem_filter.mp hi
    exact ⟨Finset.mem_range.mp (hGsub hi), hU, hP, hrun i hi⟩
  have hmap : ∀ i ∈ S, f i ∈ A := by
    intro i hi
    obtain ⟨hiN, hiU, hP, hrun⟩ := hS i hi
    have he : f i ≤ X := (Nat.floor_le_ceil _).trans (Nat.ceil_mono (hz.1 hiN.le))
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hU i hiU hrun hP⟩
  have hinj : Set.InjOn f S := by
    intro i hi j hj hh
    obtain ⟨p, hp⟩ := (hS i hi).2.2.2 0 (Nat.succ_pos ell)
    obtain ⟨q, hq⟩ := (hS j hj).2.2.2 0 (Nat.succ_pos ell)
    rw [Nat.add_zero] at hp hq
    have he₁ := threshold_eq_prime_of_freshPrimeEdge ha hz hp.1
    have he₂ := threshold_eq_prime_of_freshPrimeEdge ha hz hq.1
    have he : p = q := by simpa only [f, he₁, he₂, Nat.floor_natCast] using hh
    subst q
    exact simpleFreshPrimeEdge_unique_index ha hz hp hq
  have hcard := Finset.card_le_card_of_injOn f hmap hinj
  have hbadcard : T.card ≤ S.card + U + (N - G.card) := by
    have hh : T ⊆ S ∪ Finset.range U ∪ (Finset.range N \ G) := by
      intro i hi
      obtain ⟨hiN, hP⟩ := Finset.mem_filter.mp hi
      by_cases hg : i ∈ G
      · by_cases hiU : U ≤ i
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hg, hP⟩, hiU⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_range.mpr (by omega)))
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hiN, hg⟩)
    have h := (Finset.card_le_card hh).trans (Finset.card_union_le _ _)
    rw [Finset.card_sdiff_of_subset hGsub, Finset.card_range] at h
    exact h.trans (Nat.add_le_add_right ((Finset.card_union_le _ _).trans_eq (by rw [Finset.card_range])) _)
  change (A.card : ℝ) ≤ _ at hP
  change (X : ℝ) / Real.log (X : ℝ) ≤ _ at hXN
  have hbound : (S.card : ℝ) ≤ (ε / 4) * N := calc
    _ ≤ (A.card : ℝ) := by exact_mod_cast hcard
    _ ≤ _ := hP
    _ ≤ (5 * e) * (4 * (N : ℝ)) := mul_le_mul_of_nonneg_left hXN (by positivity)
    _ = _ := by dsimp [e]; ring
  have hUbound : (U : ℝ) ≤ (ε / 4) * N := by
    have h := hU₁.le.trans (show (U₁ : ℝ) ≤ N by exact_mod_cast hN)
    simpa only [mul_comm] using (div_le_iff₀ (show 0 < ε / 4 by positivity)).mp h
  have hGcard : G.card ≤ N := (Finset.card_le_card hGsub).trans_eq (Finset.card_range _)
  have hCast : (T.card : ℝ) ≤ S.card + (U : ℝ) + ((N : ℝ) - G.card) := by
    rw [← Nat.cast_sub hGcard]
    exact_mod_cast hbadcard
  have heq : prefixCount P N = T.card := by
    unfold prefixCount
    congr 1
  change (prefixCount P N : ℝ) ≤ _
  rw [heq]
  linarith only [hCast, hbound, hUbound, hbad, mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) N)]

/-- The fourth-moment projection of the unweighted divisor-sum sieve.
A single pair of constants works at every fixed positive logarithmic width. -/
def FourthMomentSieve : Prop :=
  ∀ c₀ : ℝ, 4 < c₀ → ∃ c K : ℝ, 0 < c ∧ c < c₀ ∧ 0 ≤ K ∧ UnweightedMajorantMoment c K

theorem ca_density_and_large_jumps_of_unweighted_majorant {a c : ℕ → ℕ} {z : ℕ → ℝ}
    {k B : ℕ} {γ α C K : ℝ} (ha : CATailEnumeration a) (hc : CAContactIndices k α a c)
    (hz : SharedThresholdCoordinates a z) (hsc : CAThresholdScales a z γ) (hB : ClassicalCAMaxMultiplicityBound B)
    (hPNT : PrimeCountingAsymptotic) (hk : 1 ≤ k) (hα : 0 < α) (hα' : α < 1)
    (hC : 0 < C) (hCα : C * (1 - α) < 1) (hK : 0 ≤ K) (hm : UnweightedMajorantMoment C K)
    (hwin : MastrostefanoInput) :
    PositiveLowerFrequency (fun i => Contact k α (a i)) ∧
      ∀ M, PositiveLowerFrequency (fun j => M ≤ omega (a (c (j + 1)) / a (c j))) := by
  have hd : 1 - α < 1 / C := (lt_div_iff₀ hC).mpr (by simpa only [mul_comm] using hCα)
  obtain ⟨η, hη, hη'⟩ := exists_between hd
  apply ca_density_and_large_jumps_of_threshold_inputs hk hα hα' ha hc hz hη
    (ca_threshold_reversal_bound ha hz hsc (by omega) hα hα')
    (ca_crowdedWindowsRare_of_unweighted_majorant ha hz hsc hB hPNT (by linarith)
      hC (by simpa only [mul_comm] using (lt_div_iff₀ hC).mp hη') hK hm)
  intro M
  have hp := ca_positive_rising_candidates_of_mastrostefano ha hz hsc hk hα hα'
    (show 0 < max M 1 by omega) hwin
  apply positiveFrequency_mono _ hp
  rintro i ⟨m, hm, hs, S, hcard, hS⟩
  exact ⟨m, hm, hs, S, (le_max_left M 1).trans hcard, hS⟩

theorem ca_density_and_large_jumps_above_three_quarters_of_fourthMomentSieve
    {a c : ℕ → ℕ} {z : ℕ → ℝ} {k B : ℕ} {α γ : ℝ}
    (ha : CATailEnumeration a) (hc : CAContactIndices k α a c)
    (hz : SharedThresholdCoordinates a z) (hsc : CAThresholdScales a z γ)
    (hB : ClassicalCAMaxMultiplicityBound B) (hPNT : PrimeCountingAsymptotic)
    (hk : 1 ≤ k) (hα : 3 / 4 < α) (hα' : α < 1)
    (hfourth : FourthMomentSieve) (hwin : MastrostefanoInput) :
    PositiveLowerFrequency (fun i => Contact k α (a i)) ∧
      ∀ M, PositiveLowerFrequency (fun j => M ≤ omega (a (c (j + 1)) / a (c j))) := by
  have hδ : 0 < 1 - α := sub_pos.mpr hα'
  obtain ⟨C, K, hC, hC', hK, hm⟩ := hfourth (1 / (1 - α))
    ((lt_div_iff₀ hδ).mpr (by linarith only [hα]))
  exact ca_density_and_large_jumps_of_unweighted_majorant ha hc hz hsc hB hPNT hk
    (by linarith only [hα]) hα' hC ((lt_div_iff₀ hδ).mp hC') hK hm hwin

end

end CAFrequency
