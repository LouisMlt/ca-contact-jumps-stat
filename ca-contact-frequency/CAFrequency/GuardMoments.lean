module

public import CAFrequency.PrimeMoments
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

open Filter Set
open scoped BigOperators Topology

namespace CAFrequency

noncomputable section

/-- Distances from an integer start in the two orientations. -/
def primeOffset (right : Bool) (n p : ℕ) : ℝ :=
  if right then (p : ℝ) - n else (n : ℝ) - p

/-- In both orientations the near endpoint is open and the far endpoint is closed. -/
def exteriorPrimes (right : Bool) (u v : ℝ) (X n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (n + ⌈v * Real.log (X : ℝ)⌉₊ + 1)).filter (fun p =>
    p.Prime ∧ u * Real.log (X : ℝ) < primeOffset right n p ∧
      primeOffset right n p ≤ v * Real.log (X : ℝ))

def guardPrimes (H : ℝ) (X n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (n + ⌈H * Real.log (X : ℝ)⌉₊ + 1)).filter (fun p =>
    p.Prime ∧ |(p : ℝ) - n| ≤ H * Real.log (X : ℝ))

def centrePrimes (w : ℝ) (X n : ℕ) : Finset ℕ := exteriorPrimes true 0 w X n

def guardRemainder (w H : ℝ) (X n : ℕ) : Finset ℕ :=
  guardPrimes H X n \ centrePrimes w X n

def IsolatedCentre (w H : ℝ) (X n : ℕ) : Prop :=
  (centrePrimes w X n).card = 1 ∧ (guardRemainder w H X n).card = 0

def dyadicWeightedMean (W : ℕ → ℕ → ℝ) (f : ℕ → ℝ) (X : ℕ) : ℝ :=
  dyadicMean (fun n => W X n * f n) X

private theorem dyadicWeightedMean_mono {W : ℕ → ℕ → ℝ} (hW : ∀ X n, 0 ≤ W X n)
    {X : ℕ} {f g : ℕ → ℝ} (hfg : ∀ n ∈ Finset.Ioc X (2 * X), f n ≤ g n) :
    dyadicWeightedMean W f X ≤ dyadicWeightedMean W g X :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun n hn =>
    mul_le_mul_of_nonneg_left (hfg n hn) (hW X n))) (Nat.cast_nonneg X)

private theorem dyadicWeightedMean_sub (W : ℕ → ℕ → ℝ) (f g : ℕ → ℝ) (X : ℕ) :
    dyadicWeightedMean W (fun n => f n - g n) X =
      dyadicWeightedMean W f X - dyadicWeightedMean W g X := by
  simp only [dyadicWeightedMean, dyadicMean, mul_sub, Finset.sum_sub_distrib, sub_div]

private theorem dyadicWeightedMean_const_mul (W : ℕ → ℕ → ℝ) (f : ℕ → ℝ) (X : ℕ) (D : ℝ) :
    dyadicWeightedMean W (fun n => D * f n) X = D * dyadicWeightedMean W f X := by
  simp only [dyadicWeightedMean, dyadicMean, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  ring

private theorem dyadicWeightedMean_sum {ι : Type*} (W : ℕ → ℕ → ℝ) (F : Finset ι)
    (f : ι → ℕ → ℝ) (X : ℕ) :
    dyadicWeightedMean W (fun n => ∑ j ∈ F, f j n) X =
      ∑ j ∈ F, dyadicWeightedMean W (f j) X := by
  simp only [dyadicWeightedMean, dyadicMean, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]

/-- Moment premises for one chosen centre, guard and suppression tolerance.
All exterior intervals use the same coefficient and variance constant. -/
structure GuardWeights (c K w H ε : ℝ) (W : ℕ → ℕ → ℝ) : Prop where
  nonnegative : ∀ X n, 0 ≤ W X n
  normalization : Tendsto (fun X => dyadicMean (W X) X) atTop (𝓝 1)
  secondBound : ∃ V : ℝ, 0 < V ∧ ∀ᶠ X in atTop, dyadicMean (fun n => (W X n) ^ 2) X ≤ V
  centreMean : Tendsto (fun X => dyadicWeightedMean W (fun n => (centrePrimes w X n).card) X)
    atTop (𝓝 w)
  centreFactorial : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ X in atTop,
    dyadicWeightedMean W (fun n =>
      ((centrePrimes w X n).card : ℝ) * (((centrePrimes w X n).card : ℝ) - 1)) X ≤ c ^ 2 * w ^ 2 + ε'
  guardMean : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ X in atTop,
    dyadicWeightedMean W (fun n => (guardRemainder w H X n).card) X ≤ ε + ε'
  exteriorMoment : ∀ (right : Bool) (u v : ℝ), H ≤ u → u < v →
    ∃ M : ℕ → ℕ → ℝ,
      (∀ᶠ X in atTop, ∀ n ∈ Finset.Ioc X (2 * X), (exteriorPrimes right u v X n).card ≤ M X n) ∧
      Tendsto (fun X => dyadicWeightedMean W (fun n => (M X n - c * (v - u)) ^ 2) X)
        atTop (𝓝 (K * (v - u)))

/-- The guarded divisor-sum input used by the single-prime argument. The
constants are fixed before the centre, guard, suppression and exterior widths. -/
def GuardMomentSieve : Prop :=
  ∀ c₀ : ℝ, 4 < c₀ → ∃ c K : ℝ, 0 < c ∧ c < c₀ ∧ 0 ≤ K ∧
    ∀ w H ε : ℝ, 0 < w → w < H → 0 < ε → ∃ W, GuardWeights c K w H ε W

theorem mem_exteriorPrimes {right : Bool} {u v : ℝ} {X n p : ℕ}
    (hu : 0 ≤ u) (hX : 1 ≤ X) :
    p ∈ exteriorPrimes right u v X n ↔
      p.Prime ∧ u * Real.log (X : ℝ) < primeOffset right n p ∧
        primeOffset right n p ≤ v * Real.log (X : ℝ) := by
  classical
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · rintro ⟨hp, hlo, hhi⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hp, hlo, hhi⟩
    have hceil := Nat.le_ceil (v * Real.log (X : ℝ))
    cases right
    · simp [primeOffset] at hlo hhi
      have hn : (p : ℝ) ≤ n := by
        have h := mul_nonneg hu (Real.log_nonneg (by exact_mod_cast hX : (1 : ℝ) ≤ X))
        linarith only [hlo, h]
      have hp : p ≤ n := by exact_mod_cast hn
      omega
    · simp [primeOffset] at hhi
      have hh : (p : ℝ) ≤ ((n + ⌈v * Real.log (X : ℝ)⌉₊ : ℕ) : ℝ) := by
        push_cast
        linarith only [hhi, hceil]
      exact Nat.lt_succ_of_le (by exact_mod_cast hh)

theorem mem_guardPrimes {H : ℝ} {X n p : ℕ} :
    p ∈ guardPrimes H X n ↔ p.Prime ∧ |(p : ℝ) - n| ≤ H * Real.log (X : ℝ) := by
  classical
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · rintro ⟨hp, hdist⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hp, hdist⟩
    have hceil := Nat.le_ceil (H * Real.log (X : ℝ))
    have h := (le_abs_self ((p : ℝ) - n)).trans (hdist.trans hceil)
    have hh : (p : ℝ) ≤ ((n + ⌈H * Real.log (X : ℝ)⌉₊ : ℕ) : ℝ) := by
      push_cast
      linarith only [h]
    exact Nat.lt_succ_of_le (by exact_mod_cast hh)

theorem mem_centrePrimes {w : ℝ} {X n p : ℕ} (hX : 1 ≤ X) :
    p ∈ centrePrimes w X n ↔ p.Prime ∧ (n : ℝ) < p ∧ (p : ℝ) - n ≤ w * Real.log (X : ℝ) := by
  rw [centrePrimes, mem_exteriorPrimes le_rfl hX]
  simp only [zero_mul, primeOffset, ite_true, sub_pos]

private theorem isolation_indicator_lower (w H : ℝ) (X n : ℕ) :
    ((centrePrimes w X n).card : ℝ) -
        ((centrePrimes w X n).card : ℝ) * (((centrePrimes w X n).card : ℝ) - 1) -
        ((guardRemainder w H X n).card : ℝ) ≤ indicator (IsolatedCentre w H X) n := by
  let P := (centrePrimes w X n).card
  let G := (guardRemainder w H X n).card
  change (P : ℝ) - P * ((P : ℝ) - 1) - G ≤ _
  by_cases h₁ : P = 1
  · by_cases hG : G = 0
    · have h : IsolatedCentre w H X n := ⟨h₁, hG⟩
      simp [indicator, h, h₁, hG]
    · have hGe : (1 : ℝ) ≤ G := by exact_mod_cast Nat.pos_of_ne_zero hG
      have hh := indicator_nonneg (IsolatedCentre w H X) n
      rw [h₁]
      norm_num
      linarith only [hGe, hh]
  · have h : ¬IsolatedCentre w H X n := fun hh => h₁ hh.1
    rw [indicator, ite_eq_right h]
    by_cases hP : P = 0
    · simp [hP]
    have hP2 : (2 : ℝ) ≤ P := by exact_mod_cast (show 2 ≤ P by omega)
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    have hG0 : (0 : ℝ) ≤ G := Nat.cast_nonneg _
    nlinarith only [mul_nonneg hP0 (sub_nonneg.mpr hP2), hG0]

theorem isolation_weight_lower {c K w H : ℝ} {W : ℕ → ℕ → ℝ} (hw : 0 < w)
    (hsmall : c ^ 2 * w ^ 2 ≤ w / 8) (hW : GuardWeights c K w H (w / 16) W) :
    ∀ᶠ X in atTop, 5 * w / 8 ≤ dyadicWeightedMean W (indicator (IsolatedCentre w H X)) X := by
  have he : 0 < w / 16 := by positivity
  filter_upwards [hW.centreMean.eventually (Ioi_mem_nhds (show w - w / 16 < w by linarith)),
    hW.centreFactorial (w / 16) he, hW.guardMean (w / 16) he] with X hc hf hg
  have h := dyadicWeightedMean_mono hW.nonnegative (X := X) (fun n _ => isolation_indicator_lower w H X n)
  rw [dyadicWeightedMean_sub, dyadicWeightedMean_sub] at h
  change w - w / 16 < dyadicWeightedMean W (fun n => (centrePrimes w X n).card) X at hc
  linarith only [h, hc, hf, hg, hsmall]

/-- A weighted upper-tail estimate at one fixed exterior interval. -/
theorem exterior_weight_upper_tail {c K w H ε u v D : ℝ} {W : ℕ → ℕ → ℝ}
    (hW : GuardWeights c K w H ε W) {right : Bool} (hu : H ≤ u) (hv : u < v)
    (hD : 0 < D) {q : ℝ} (hq : c * (v - u) + D ≤ q) :
    ∀ᶠ X in atTop,
      dyadicWeightedMean W (indicator (fun n => q ≤ (exteriorPrimes right u v X n).card)) X ≤
        (K + 1) * (v - u) / D ^ 2 := by
  obtain ⟨M, hdom, hmoment⟩ := hW.exteriorMoment right u v hu hv
  have hvu := sub_pos.mpr hv
  have hlim : K * (v - u) < (K + 1) * (v - u) := by nlinarith only [hvu]
  filter_upwards [hdom, hmoment.eventually (Iio_mem_nhds hlim)] with X hd hm
  let p n := q ≤ (exteriorPrimes right u v X n).card
  have h := dyadicWeightedMean_mono hW.nonnegative (X := X)
    (f := fun n => D ^ 2 * indicator p n) (g := fun n => (M X n - c * (v - u)) ^ 2) (by
      intro n hn
      by_cases hp : p n
      · have hb := hq.trans (hp.trans (hd n hn))
        rw [indicator, ite_eq_left hp, mul_one]
        exact sq_le_sq' (by linarith only [hb, hD]) (by linarith only [hb])
      · simp only [indicator, hp, ite_false, mul_zero, sq_nonneg])
  rw [dyadicWeightedMean_const_mul] at h
  apply (le_div_iff₀ (pow_pos hD 2)).mpr
  rw [mul_comm]
  exact h.trans hm.le

def dyadicGoodStarts (p : ℕ → Prop) (X : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc X (2 * X)).filter p

theorem mem_dyadicGoodStarts {p : ℕ → Prop} {X n : ℕ} :
    n ∈ dyadicGoodStarts p X ↔ n ∈ Finset.Ioc X (2 * X) ∧ p n := by
  classical
  simp only [dyadicGoodStarts, Finset.mem_filter]

def dyadicGoodFraction (p : ℕ → Prop) (X : ℕ) : ℝ :=
  ((dyadicGoodStarts p X).card : ℝ) / X

theorem dyadicWeightedMean_cauchy (W : ℕ → ℕ → ℝ) (p : ℕ → Prop) {X : ℕ} (hX : 0 < X) :
    dyadicWeightedMean W (indicator p) X ^ 2 ≤
      dyadicGoodFraction p X * dyadicMean (fun n => (W X n) ^ 2) X := by
  classical
  let T := Finset.Ioc X (2 * X)
  let G := dyadicGoodStarts p X
  have hG : G ⊆ T := Finset.filter_subset _ _
  have hs : ∑ n ∈ G, W X n = ∑ n ∈ T, W X n * indicator p n := by
    calc
      _ = ∑ n ∈ T with p n, W X n := by
        apply Finset.sum_congr _ (fun n _ => rfl)
        ext n
        simp [G, dyadicGoodStarts, T]
      _ = _ := by
        rw [Finset.sum_filter]
        exact Finset.sum_congr rfl fun n _ => by by_cases h : p n <;> simp [indicator, h]
  have h := Finset.sum_mul_sq_le_sq_mul_sq G (fun n => W X n) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at h
  rw [hs] at h
  have hb : ∑ n ∈ G, (W X n) ^ 2 ≤ ∑ n ∈ T, (W X n) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hG (fun _ _ _ => sq_nonneg _)
  have hh := h.trans (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg G.card))
  have hX' : (0 : ℝ) < X := by exact_mod_cast hX
  have hhn := div_le_div_of_nonneg_right hh (pow_nonneg hX'.le 2)
  change ((∑ n ∈ T, W X n * indicator p n) / (X : ℝ)) ^ 2 ≤
    ((G.card : ℝ) / X) * ((∑ n ∈ T, (W X n) ^ 2) / X)
  simpa only [div_pow, div_mul_div_comm, ← pow_two, mul_one, mul_comm (G.card : ℝ)] using hhn

theorem dyadicGoodFraction_lower_of_weighted {W : ℕ → ℕ → ℝ} {p : ℕ → ℕ → Prop}
    {d V : ℝ} (hd : 0 < d) (hV : 0 < V)
    (hbound : ∀ᶠ X in atTop, d ≤ dyadicWeightedMean W (indicator (p X)) X)
    (hsquare : ∀ᶠ X in atTop, dyadicMean (fun n => (W X n) ^ 2) X ≤ V) :
    ∀ᶠ X in atTop, d ^ 2 / V ≤ dyadicGoodFraction (p X) X := by
  filter_upwards [hbound, hsquare, eventually_ge_atTop (1 : ℕ)] with X hX hS hX1
  apply (div_le_iff₀ hV).mpr
  have h := dyadicWeightedMean_cauchy W (p X) (show 0 < X by omega)
  have h' := (sq_le_sq' (by linarith only [hd, hX]) hX).trans h
  exact h'.trans (mul_le_mul_of_nonneg_left hS (by unfold dyadicGoodFraction; positivity))

theorem exteriorPrimes_mono_far {right : Bool} {u v v' : ℝ} {X n : ℕ} (hX : 1 ≤ X)
    (hu : 0 ≤ u) (hv : v ≤ v') : exteriorPrimes right u v X n ⊆ exteriorPrimes right u v' X n := by
  intro p hp
  obtain ⟨hp, hlo, hhi⟩ := (mem_exteriorPrimes hu hX).mp hp
  exact (mem_exteriorPrimes hu hX).mpr ⟨hp, hlo, hhi.trans (mul_le_mul_of_nonneg_right hv
    (Real.log_nonneg (by exact_mod_cast hX)))⟩

/-- A start with an isolated centre and a two-sided prime count envelope,
simultaneously for all endpoint radii up to T. -/
def ProtectedPrimeStart (β w H T : ℝ) (X n : ℕ) : Prop :=
  IsolatedCentre w H X n ∧ ∀ (right : Bool) (t : ℝ), H < t → t ≤ T →
    ((exteriorPrimes right H t X n).card : ℝ) < t / β - (1 + w / β)

/-- One lower proportion works at every fixed exterior observation radius.
The eventual dyadic cutoff may depend on that radius. -/
def UniformPrimeEnvelope (β : ℝ) : Prop :=
  ∃ w H d : ℝ, 0 < w ∧ w < H ∧ 0 < d ∧ ∀ T : ℝ, ∀ᶠ X in atTop,
    d ≤ dyadicGoodFraction (ProtectedPrimeStart β w H T X) X

private theorem finite_shell_sum {r : ℝ} (hr : 1 < r) (L : ℕ) :
    (∑ j ∈ Finset.range L, r⁻¹ ^ j) ≤ (1 - r⁻¹)⁻¹ := by
  have hr0 := zero_lt_one.trans hr
  have h := (inv_lt_one₀ hr0).mpr hr
  rw [← one_div (1 - r⁻¹)]
  apply (le_div_iff₀ (sub_pos.mpr h)).mpr
  rw [geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg (inv_nonneg.mpr hr0.le) _)

/-- The weighted sieve controls both sides of the isolated prime at every
fixed observation radius. The guard and the Cauchy--Schwarz constant are
chosen once, before the observation radius. -/
theorem uniformPrimeEnvelope_of_guardMomentSieve {β : ℝ}
    (hβ : 0 < β) (hβ' : β < 1 / 4) (hGuard : GuardMomentSieve) :
    UniformPrimeEnvelope β := by
  classical
  obtain ⟨c, K, hc, hcβ, hK, hguard⟩ := hGuard (1 / β)
    ((lt_div_iff₀ hβ).mpr (by linarith only [hβ']))
  have hcβ' := (lt_div_iff₀ hβ).mp hcβ
  obtain ⟨r, hr, hrc⟩ := exists_between
    (show (1 : ℝ) < 1 / (β * c) from (lt_div_iff₀ (mul_pos hβ hc)).mpr (by
      simpa only [one_mul, mul_comm β c] using hcβ'))
  have hr0 := zero_lt_one.trans hr
  have hcr : c * r < 1 / β := (lt_div_iff₀ hβ).mpr (by
    have h := (lt_div_iff₀ (mul_pos hβ hc)).mp hrc
    simpa only [mul_assoc, mul_comm, mul_left_comm] using h)
  let d₀ := 1 / β - c * r
  have hd₀ : 0 < d₀ := sub_pos.mpr hcr
  let w := min (1 / 2) (1 / (8 * c ^ 2))
  have hw : 0 < w := lt_min (by norm_num) (by positivity)
  have hc2 : c ^ 2 * w ^ 2 ≤ w / 8 := by
    have h := (le_div_iff₀ (show 0 < 8 * c ^ 2 by positivity)).mp
      (min_le_right (1 / 2 : ℝ) (1 / (8 * c ^ 2)))
    have hh := mul_le_mul_of_nonneg_right h hw.le
    nlinarith only [hh]
  let a₀ := 1 + w / β
  let C₀ := 4 * (K + 1) * r / d₀ ^ 2
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  have hgeom : 0 < 1 - r⁻¹ := sub_pos.mpr ((inv_lt_one₀ hr0).mpr hr)
  let A := 2 * C₀ / (1 - r⁻¹)
  have hA : 0 < A := by dsimp [A]; positivity
  let H := max (w + 1) (max (2 * a₀ / d₀) (8 * A / w))
  have hwH : w < H := (lt_add_one w).trans_le (le_max_left _ _)
  have hH : 0 < H := hw.trans hwH
  have ha₀ : 2 * a₀ ≤ H * d₀ := (div_le_iff₀ hd₀).mp
    ((le_max_left _ _).trans (le_max_right _ _))
  have hbudget : A / H ≤ w / 8 := by
    have h := (div_le_iff₀ hw).mp (show 8 * A / w ≤ H from (le_max_right _ _).trans (le_max_right _ _))
    apply (div_le_iff₀ hH).mpr
    nlinarith only [h]
  obtain ⟨W, hW⟩ := hguard w H (w / 16) hw hwH (by positivity)
  obtain ⟨V, hV, hVW⟩ := hW.secondBound
  refine ⟨w, H, (w / 2) ^ 2 / V, hw, hwH, by positivity, fun T => ?_⟩
  let t (j : ℕ) := H * r ^ j
  have htpos (j : ℕ) : 0 < t j := by dsimp [t]; positivity
  have hts (j : ℕ) : t (j + 1) = t j * r := by dsimp [t]; rw [pow_succ, mul_assoc]
  have htmono : StrictMono t := strictMono_nat_of_lt_succ fun j => by
    rw [hts]
    exact lt_mul_of_one_lt_right (htpos j) hr
  have ht₀ : t 0 = H := by simp [t]
  have hHt (j : ℕ) : H ≤ t j := ht₀ ▸ htmono.monotone (Nat.zero_le j)
  obtain ⟨L, hL⟩ := pow_unbounded_of_one_lt (T / H) hr
  have hT : T < t L := by
    simpa only [t, mul_comm H] using (div_lt_iff₀ hH).mp hL
  let Bad (q : Bool × ℕ) (X n : ℕ) :=
    t q.2 / β - a₀ ≤ (exteriorPrimes q.1 H (t (q.2 + 1)) X n).card
  let F : Finset (Bool × ℕ) := Finset.univ ×ˢ Finset.range L
  have hshell (q : Bool × ℕ) : ∀ᶠ X in atTop,
      dyadicWeightedMean W (indicator (Bad q X)) X ≤ C₀ / t q.2 := by
    let j := q.2
    have htH : H < t (j + 1) := (hHt j).trans_lt (htmono (Nat.lt_succ_self _))
    have hD : 0 < d₀ * t j / 2 := by positivity
    have hthreshold : c * (t (j + 1) - H) + d₀ * t j / 2 ≤ t j / β - a₀ := by
      have hh := mul_le_mul_of_nonneg_right (hHt j) hd₀.le
      have h := mul_nonneg hc.le hH.le
      rw [hts]
      dsimp only [d₀] at ha₀ hh ⊢
      simp only [div_eq_mul_inv] at ha₀ hh ⊢
      nlinarith only [ha₀, hh, h]
    filter_upwards [exterior_weight_upper_tail hW (right := q.1) le_rfl htH hD hthreshold]
      with X hX
    refine hX.trans ?_
    have hwidth : t (j + 1) - H ≤ r * t j := by rw [hts]; linarith only [hH]
    calc
      _ ≤ (K + 1) * (r * t j) / (d₀ * t j / 2) ^ 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hwidth (by positivity)) (by positivity)
      _ = _ := by
        change _ = C₀ / t j
        dsimp only [C₀]
        field_simp [hd₀.ne', (htpos j).ne']
        ring
  have hshells : ∀ᶠ X in atTop, ∀ q ∈ F,
      dyadicWeightedMean W (indicator (Bad q X)) X ≤ C₀ / t q.2 :=
    (Filter.eventually_all_finset F).mpr fun q _ => hshell q
  have hsum : (∑ q ∈ F, C₀ / t q.2) ≤ w / 8 := by
    have he (j : ℕ) : C₀ / t j = (C₀ / H) * r⁻¹ ^ j := by
      rw [inv_pow]
      dsimp only [t]
      field_simp [hH.ne', (pow_pos hr0 _).ne']
    change (∑ q ∈ Finset.univ ×ˢ Finset.range L, C₀ / t q.2) ≤ w / 8
    rw [Finset.sum_product]
    simp only [he, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_bool,
      Nat.cast_ofNat]
    have h := mul_le_mul_of_nonneg_left (finite_shell_sum hr L) (show 0 ≤ 2 * (C₀ / H) by positivity)
    calc
      _ = (2 * (C₀ / H)) * (∑ j ∈ Finset.range L, r⁻¹ ^ j) := by ring
      _ ≤ _ := h
      _ = A / H := by dsimp [A]; field_simp [hH.ne', hgeom.ne']
      _ ≤ _ := hbudget
  have hweighted : ∀ᶠ X in atTop,
      w / 2 ≤ dyadicWeightedMean W (indicator (ProtectedPrimeStart β w H T X)) X := by
    filter_upwards [isolation_weight_lower hw hc2 hW, hshells, eventually_ge_atTop (1 : ℕ)]
      with X hIso hS hX
    have hf (n : ℕ) : IsolatedCentre w H X n → (∀ q ∈ F, ¬ Bad q X n) →
        ProtectedPrimeStart β w H T X n := by
      intro hi hnb
      refine ⟨hi, fun right s hs hsT => ?_⟩
      have hex : ∃ j, s ≤ t j := ⟨L, hsT.trans hT.le⟩
      let J := Nat.find hex
      have hJ : s ≤ t J := Nat.find_spec hex
      have hJ0 : 0 < J := by
        by_contra! h
        have h0 : J = 0 := by omega
        exact hs.not_ge (by rwa [h0, ht₀] at hJ)
      let j := J - 1
      have hjJ : j + 1 = J := by dsimp [j]; omega
      have hjL : j < L := by
        have h := Nat.find_min' hex (hsT.trans hT.le)
        change J ≤ L at h
        omega
      have hA := hnb (right, j) (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hjL⟩)
      change ¬ (t j / β - a₀ ≤ ((exteriorPrimes right H (t (j + 1)) X n).card : ℝ)) at hA
      have hR : s ≤ t (j + 1) := by rwa [hjJ]
      have hL : t j < s := lt_of_not_ge (Nat.find_min hex (show j < J by omega))
      have hCard := Finset.card_le_card (exteriorPrimes_mono_far (right := right) (n := n) hX hH.le hR)
      exact (show ((exteriorPrimes right H s X n).card : ℝ) ≤
        (exteriorPrimes right H (t (j + 1)) X n).card by exact_mod_cast hCard).trans_lt
        ((lt_of_not_ge hA).trans (sub_lt_sub_right (div_lt_div_of_pos_right hL hβ) a₀))
    have hp (n : ℕ) :
        indicator (IsolatedCentre w H X) n - ∑ q ∈ F, indicator (Bad q X) n ≤
          indicator (ProtectedPrimeStart β w H T X) n := by
      have hsum0 : 0 ≤ ∑ q ∈ F, indicator (Bad q X) n :=
        Finset.sum_nonneg fun q _ => indicator_nonneg _ n
      by_cases hI : IsolatedCentre w H X n
      · by_cases hf' : ProtectedPrimeStart β w H T X n
        · simp only [indicator, hI, hf', ite_true]
          exact sub_le_self _ hsum0
        · have hb : ∃ q ∈ F, Bad q X n := by
            by_contra h
            exact hf' (hf n hI fun q hq hbad => h ⟨q, hq, hbad⟩)
          obtain ⟨q, hq, hb⟩ := hb
          have h := Finset.single_le_sum (f := fun q => indicator (Bad q X) n)
            (fun a _ => indicator_nonneg _ n) hq
          have h₁ : indicator (Bad q X) n = 1 := ite_eq_left hb
          rw [h₁] at h
          rw [show indicator (IsolatedCentre w H X) n = 1 from ite_eq_left hI,
            show indicator (ProtectedPrimeStart β w H T X) n = 0 from ite_eq_right hf']
          linarith only [h]
      · rw [show indicator (IsolatedCentre w H X) n = 0 from ite_eq_right hI]
        linarith only [hsum0, indicator_nonneg (ProtectedPrimeStart β w H T X) n]
    have h := dyadicWeightedMean_mono hW.nonnegative (X := X) (fun n _ => hp n)
    rw [dyadicWeightedMean_sub, dyadicWeightedMean_sum] at h
    have hS' := (Finset.sum_le_sum hS).trans hsum
    linarith only [h, hIso, hS']
  exact dyadicGoodFraction_lower_of_weighted (by positivity) hV hweighted hVW

end

end CAFrequency
