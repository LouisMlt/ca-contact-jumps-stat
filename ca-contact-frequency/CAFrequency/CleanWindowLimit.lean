module

public import CAFrequency.CleanSlopeComparison
public import Mathlib.Algebra.Ring.GeomSum

@[expose] public section

open Filter FixedLevelFaithful
open scoped BigOperators Topology

namespace CAFrequency

noncomputable section

theorem log_ratio_gap_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (b - a) / b ≤ Real.log b - Real.log a ∧ Real.log b - Real.log a ≤ (b - a) / a := by
  rw [← Real.log_div hb.ne' ha.ne']
  constructor
  · convert Real.one_sub_inv_le_log_of_pos (div_pos hb ha) using 1
    field_simp [ha.ne', hb.ne']
  · convert Real.log_le_sub_one_of_pos (div_pos hb ha) using 1
    field_simp [ha.ne']

private theorem ordinate_normalization_error {k : ℕ} (hk : 0 < k) {p : ℝ} (hp : 0 < p) :
    0 ≤ Real.log (p * A k p) - Real.log (k : ℝ) ∧
      Real.log (p * A k p) - Real.log (k : ℝ) ≤ (k : ℝ) / p := by
  let x := 1 + 1 / p
  have hx : 1 ≤ x := by dsimp [x]; linarith [one_div_pos.mpr hp]
  have hsum : p * A k p = ∑ j ∈ Finset.range k, x ^ j := by
    have h := geom_sum_mul x k
    have hx' : x - 1 = 1 / p := by dsimp [x]; ring
    rw [hx'] at h
    unfold A
    change p * (x ^ k - 1) = _
    rw [← h]
    field_simp [hp.ne']
  have hlow : (k : ℝ) ≤ p * A k p := by
    rw [hsum]
    simpa using Finset.sum_le_sum (s := Finset.range k) (fun j _ => one_le_pow₀ (n := j) hx)
  have hhi : p * A k p ≤ (k : ℝ) * x ^ k := by
    rw [hsum]
    simpa [nsmul_eq_mul] using Finset.sum_le_sum (s := Finset.range k)
      (fun j hj => pow_le_pow_right₀ hx (Finset.mem_range.mp hj).le)
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast hk
  refine ⟨sub_nonneg.mpr (Real.log_le_log hk0 hlow), ?_⟩
  have hlog := Real.log_le_log (hk0.trans_le hlow) hhi
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  rw [Real.log_mul hk0.ne' (pow_ne_zero _ hx0.ne'), Real.log_pow] at hlog
  have hxlog := Real.log_le_sub_one_of_pos hx0
  have h := mul_le_mul_of_nonneg_left hxlog hk0.le
  calc
    _ ≤ (k : ℝ) * Real.log x := sub_le_iff_le_add.mpr (by simpa only [add_comm] using hlog)
    _ ≤ (k : ℝ) * (x - 1) := h
    _ = _ := by dsimp [x]; ring

/-- Exact change of the log slopes on consecutive fresh-prime edges whose
base state has logarithm `t`. -/
def cleanPairLogSlopeChange (k : ℕ) (α t p q : ℝ) : ℝ :=
  (k : ℝ) * Real.log (1 + 1 / p) + (Real.log (A k q) - Real.log (A k p)) +
    (Real.log (Real.log p) - Real.log (Real.log q)) +
    (Real.log (avgDerivative t (Real.log p) α) -
      Real.log (avgDerivative (t + Real.log p) (Real.log q) α))

theorem ca_clean_pair_log_slope_change {a : ℕ → ℕ} (ha : CATailEnumeration a)
    {i k p q : ℕ} {α : ℝ} (hk : 1 ≤ k) (hα : 0 < α) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpn : ¬ p ∣ a i) (hqn : ¬ q ∣ a (i + 1)) (hstep : a (i + 1) = a i * p)
    (hstep' : a (i + 2) = a (i + 1) * q) :
    Real.log (caSlope k α a (i + 1) / caSlope k α a i) =
      cleanPairLogSlopeChange k α (Real.log (a i : ℝ)) p q := by
  have hn : 1 < a i := by have := (tail_state_allowed ha i).2; omega
  have hn0 : 0 < a i := by omega
  have ht := Real.log_pos (show 1 < (a i : ℝ) by exact_mod_cast hn)
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hq0 : 0 < (q : ℝ) := by exact_mod_cast hq.pos
  have hd := Real.log_pos (show 1 < (p : ℝ) by exact_mod_cast hp.one_lt)
  have hd' := Real.log_pos (show 1 < (q : ℝ) by exact_mod_cast hq.one_lt)
  have hd1 := avgDerivative_pos ht hd hα
  have hd2 := avgDerivative_pos (add_pos ht hd) hd' hα
  have hpA := A_pos hk hp0
  have hqA := A_pos hk hq0
  have hr := rho_pos hn0
  have hpL : 0 < 1 + 1 / (p : ℝ) := by positivity
  rw [ca_clean_slope_factorization ha hα hq hqn hstep',
    ca_clean_slope_factorization ha hα hp hpn hstep, hstep,
    rho_mul_fresh_prime hp hpn, Nat.cast_mul, Real.log_mul (by exact_mod_cast hn0.ne') hp0.ne']
  have hden1 := mul_pos (mul_pos hd hα) hd1
  have hden2 := mul_pos (mul_pos hd' hα) hd2
  rw [Real.log_div (div_pos (mul_pos (pow_pos (mul_pos hr hpL) _) hqA) hden2).ne'
    (div_pos (mul_pos (pow_pos hr _) hpA) hden1).ne',
    Real.log_div (mul_pos (pow_pos (mul_pos hr hpL) _) hqA).ne' hden2.ne',
    Real.log_div (mul_pos (pow_pos hr _) hpA).ne' hden1.ne',
    Real.log_mul (pow_pos (mul_pos hr hpL) _).ne' hqA.ne',
    Real.log_mul (pow_pos hr _).ne' hpA.ne', Real.log_pow, Real.log_pow,
    Real.log_mul hr.ne' hpL.ne', Real.log_mul (mul_pos hd hα).ne' hd1.ne',
    Real.log_mul (mul_pos hd' hα).ne' hd2.ne', Real.log_mul hd.ne' hα.ne',
    Real.log_mul hd'.ne' hα.ne']
  unfold cleanPairLogSlopeChange
  ring

theorem tendsto_clean_pair_log_slope_expansion {ι : Type*} {l : Filter ι}
    {k : ℕ} (hk : 0 < k) {α K : ℝ} (hα : 0 < α)
    {p q t : ι → ℝ} (hp : ∀ i, 1 < p i) (hpq : ∀ i, p i ≤ q i) (ht : ∀ i, 0 < t i)
    (hpInf : Tendsto p l atTop) (htp : Tendsto (fun i => t i / p i) l (𝓝 1))
    (hgap : ∀ i, q i - p i ≤ K * Real.log (p i)) :
    Tendsto (fun i => (p i / Real.log (p i)) * cleanPairLogSlopeChange k α (t i) (p i) (q i) -
      ((1 - α) - (q i - p i) / Real.log (p i))) l (𝓝 0) := by
  let d := Real.log ∘ p
  let e := Real.log ∘ q
  let w (i : ι) := p i / d i
  let r (i : ι) := (q i - p i) / p i
  let g (i : ι) := (q i - p i) / d i
  have hp0 (i : ι) : 0 < p i := zero_lt_one.trans (hp i)
  have hq0 (i : ι) : 0 < q i := (hp0 i).trans_le (hpq i)
  have hd (i : ι) : 0 < d i := Real.log_pos (hp i)
  have he (i : ι) : 0 < e i := Real.log_pos ((hp i).trans_le (hpq i))
  have hw (i : ι) : 0 ≤ w i := div_nonneg (hp0 i).le (hd i).le
  have hg (i : ι) : 0 ≤ g i := div_nonneg (sub_nonneg.mpr (hpq i)) (hd i).le
  have hgK (i : ι) : g i ≤ K := (div_le_iff₀ (hd i)).mpr (hgap i)
  have hdInf : Tendsto d l atTop := Real.tendsto_log_atTop.comp hpInf
  have hdp : Tendsto (fun i => d i / p i) l (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact h.comp hpInf
  have hr : Tendsto r l (𝓝 0) := by
    have h := hdp.const_mul K
    rw [mul_zero] at h
    refine tendsto_const_nhds.squeeze h (fun i => div_nonneg (sub_nonneg.mpr (hpq i)) (hp0 i).le) ?_
    intro i
    change r i ≤ K * (d i / p i)
    simpa only [r, d, Function.comp_apply, mul_div_assoc] using
      div_le_div_of_nonneg_right (hgap i) (hp0 i).le
  have hlogpq (i : ι) : 0 ≤ e i - d i ∧ e i - d i ≤ r i :=
    ⟨sub_nonneg.mpr (Real.log_le_log (hp0 i) (hpq i)), (log_ratio_gap_bounds (hp0 i) (hq0 i)).2⟩
  have heDiff := tendsto_const_nhds.squeeze hr (fun i => (hlogpq i).1) (fun i => (hlogpq i).2)
  have hed : Tendsto (fun i => e i / d i) l (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).add (heDiff.div_atTop hdInf)
    rw [add_zero] at h
    refine h.congr (fun i => ?_)
    change 1 + (e i - d i) / d i = e i / d i
    field_simp [(hd i).ne']; ring
  have hP0 : Tendsto (fun i => w i * Real.log (1 + 1 / p i)) l (𝓝 0) := by
    refine tendsto_const_nhds.squeeze (tendsto_inv_atTop_zero.comp hdInf) ?_ ?_
    · intro i
      exact mul_nonneg (hw i) (Real.log_nonneg (by linarith [one_div_pos.mpr (hp0 i)]))
    · intro i
      have h := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (add_pos zero_lt_one (one_div_pos.mpr (hp0 i)))) (hw i)
      have heq : w i * (1 + 1 / p i - 1) = (d i)⁻¹ := by
        dsimp [w]; field_simp [(hd i).ne', (hp0 i).ne']; ring
      rw [heq] at h
      exact h
  have hnorm (s : ι → ℝ) (hs : ∀ i, p i ≤ s i) :
      Tendsto (fun i => w i * (Real.log (s i * A k (s i)) - Real.log (k : ℝ))) l (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp hdInf).const_mul (k : ℝ)
    rw [mul_zero] at h
    apply tendsto_const_nhds.squeeze h
    · intro i
      exact mul_nonneg (hw i) (ordinate_normalization_error hk ((hp0 i).trans_le (hs i))).1
    · intro i
      have hq := (hp0 i).trans_le (hs i)
      calc
        _ ≤ w i * ((k : ℝ) / s i) :=
          mul_le_mul_of_nonneg_left (ordinate_normalization_error hk hq).2 (hw i)
        _ ≤ w i * ((k : ℝ) / p i) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (hp0 i) (hs i)) (hw i)
        _ = _ := by
          change w i * ((k : ℝ) / p i) = (k : ℝ) * (d i)⁻¹
          dsimp [w]
          field_simp [(hp0 i).ne']
  have hprimeError : Tendsto (fun i => g i - w i * (e i - d i)) l (𝓝 0) := by
    have h := hr.const_mul K
    rw [mul_zero] at h
    apply tendsto_const_nhds.squeeze h
    · intro i
      have hx := mul_le_mul_of_nonneg_left (hlogpq i).2 (hw i)
      have heq : w i * r i = g i := by dsimp [w, r, g]; field_simp [(hp0 i).ne']
      exact sub_nonneg.mpr (hx.trans_eq heq)
    · intro i
      have hlow := mul_le_mul_of_nonneg_left (log_ratio_gap_bounds (hp0 i) (hq0 i)).1 (hw i)
      have heq : g i - w i * ((q i - p i) / q i) = g i * ((q i - p i) / q i) := by
        dsimp [w, g]
        field_simp [(hq0 i).ne', (hd i).ne']
      calc
        _ ≤ g i - w i * ((q i - p i) / q i) := sub_le_sub_left hlow _
        _ = _ := heq
        _ ≤ g i * r i := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (sub_nonneg.mpr (hpq i)) (hp0 i) (hpq i)) (hg i)
        _ ≤ K * r i := mul_le_mul_of_nonneg_right (hgK i) (div_nonneg (sub_nonneg.mpr (hpq i)) (hp0 i).le)
  have hlogs : Tendsto (fun i => w i * (Real.log (e i) - Real.log (d i))) l (𝓝 0) := by
    have h := (tendsto_inv_atTop_zero.comp hdInf).const_mul K
    rw [mul_zero] at h
    apply tendsto_const_nhds.squeeze h
    · intro i
      exact mul_nonneg (hw i) (sub_nonneg.mpr (Real.log_le_log (hd i) (sub_nonneg.mp (hlogpq i).1)))
    · intro i
      calc
        _ ≤ w i * ((e i - d i) / d i) := mul_le_mul_of_nonneg_left
          (log_ratio_gap_bounds (hd i) (he i)).2 (hw i)
        _ ≤ w i * (r i / d i) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (hlogpq i).2 (hd i).le) (hw i)
        _ = g i / d i := by dsimp [w, r, g]; field_simp [(hp0 i).ne']
        _ ≤ _ := by
          change g i / d i ≤ K * (d i)⁻¹
          simpa only [div_eq_mul_inv] using div_le_div_of_nonneg_right (hgK i) (hd i).le
  have hpt : Tendsto (fun i => p i / t i) l (𝓝 1) := by
    have h := htp.inv₀ one_ne_zero
    simpa only [inv_div, inv_one] using h
  have hptd : Tendsto (fun i => p i / (t i + d i)) l (𝓝 1) := by
    have h := (htp.add hdp).inv₀ (show (1 : ℝ) + 0 ≠ 0 by norm_num)
    simp only [add_zero, inv_one] at h
    refine h.congr (fun i => ?_)
    rw [← add_div, inv_div]
  have hbase : Tendsto (fun i => w i * (Real.log (t i + d i) - Real.log (t i))) l (𝓝 1) := by
    refine hptd.squeeze hpt ?_ ?_
    · intro i
      have h := mul_le_mul_of_nonneg_left (log_ratio_gap_bounds (ht i) (add_pos (ht i) (hd i))).1 (hw i)
      have heq : w i * ((t i + d i - t i) / (t i + d i)) = p i / (t i + d i) := by
        dsimp [w]; field_simp [(hd i).ne']; ring
      rwa [heq] at h
    · intro i
      have h := mul_le_mul_of_nonneg_left (log_ratio_gap_bounds (ht i) (add_pos (ht i) (hd i))).2 (hw i)
      have heq : w i * ((t i + d i - t i) / t i) = p i / t i := by
        dsimp [w]; field_simp [(hd i).ne']; ring
      rwa [heq] at h
  let u (i : ι) := d i / t i
  let v (i : ι) := e i / (t i + d i)
  let L (s : ℝ) := Real.log (normalizedPowerIncrement α s)
  have htvar : Tendsto (fun i => w i * |u i - v i|) l (𝓝 0) := by
    have h := (hpt.sub (hptd.mul hed)).abs
    simp only [mul_one, sub_self, abs_zero] at h
    refine h.congr (fun i => ?_)
    rw [← abs_of_nonneg (hw i), ← abs_mul]
    congr 1
    dsimp [u, v, w]
    field_simp [(hd i).ne']
  have hnormWidth : Tendsto (fun i => w i * (L (u i) - L (v i))) l (𝓝 0) := by
    have h := htvar.const_mul |α - 1|
    rw [mul_zero] at h
    apply (tendsto_zero_iff_abs_tendsto_zero _).2
    refine tendsto_const_nhds.squeeze h (fun i => abs_nonneg _) ?_
    intro i
    change |w i * (L (u i) - L (v i))| ≤ |α - 1| * (w i * |u i - v i|)
    rw [abs_mul, abs_of_nonneg (hw i)]
    calc
      _ ≤ w i * (|α - 1| * |u i - v i|) := mul_le_mul_of_nonneg_left
        (log_normalizedPowerIncrement_lipschitz hα (div_pos (hd i) (ht i))
          (div_pos (he i) (add_pos (ht i) (hd i)))) (hw i)
      _ = _ := by ring
  have hsum := (((((hP0.const_mul (k : ℝ)).add (hnorm q hpq)).sub
    (hnorm p (fun _ => le_rfl))).add hprimeError).sub hlogs).add
    ((((hbase.const_mul (1 - α)).sub (tendsto_const_nhds (x := (1 - α))))).add hnormWidth)
  simp only [mul_zero, mul_one, sub_self, add_zero] at hsum
  refine hsum.congr (fun i => ?_)
  have hA (s : ℝ) (hs : 0 < s) : Real.log (A k s) = Real.log (s * A k s) - Real.log s := by
    rw [Real.log_mul hs.ne' (A_pos hk hs).ne']; ring
  have hM (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
      Real.log (avgDerivative x y α) = (α - 1) * Real.log x + L (y / x) := by
    have hn : 0 < normalizedPowerIncrement α (y / x) :=
      avgDerivative_pos zero_lt_one (div_pos hy hx) hα
    rw [avgDerivative_factorization hx hy, Real.log_mul (Real.rpow_pos_of_pos hx _).ne'
      hn.ne', Real.log_rpow hx]
  unfold cleanPairLogSlopeChange
  rw [hA _ (hp0 i), hA _ (hq0 i), hM (t i) (Real.log (p i)) (ht i) (hd i),
    hM (t i + Real.log (p i)) (Real.log (q i)) (add_pos (ht i) (hd i)) (he i)]
  dsimp only [d, e, w, g, u, v, Function.comp_apply]
  ring

end

end CAFrequency
