module

public import CAFrequency.CleanSlopeComparison
public import CAFrequency.LocalSecants
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.Order.Lattice

@[expose] public section

open Filter Set FixedLevelFaithful
open scoped BigOperators Topology

namespace CAFrequency

noncomputable section

theorem tendsto_normalizedPowerIncrement_one {ι : Type*} {l : Filter ι} {α : ℝ}
    (hα : 0 < α) {u : ι → ℝ} (hu : Tendsto u l (𝓝 0))
    (hpos : ∀ᶠ i in l, 0 < u i) :
    Tendsto (fun i => normalizedPowerIncrement α (u i)) l (𝓝 1) := by
  have hd : HasDerivAt (fun x : ℝ => x ^ α) (α * 1 ^ (α - 1)) 1 :=
    Real.hasDerivAt_rpow_const (Or.inl one_ne_zero)
  have hs := hd.tendsto_slope_zero_right.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu hpos)
  simp only [Real.one_rpow, mul_one] at hs
  have hlim := hs.div_const α
  rw [div_self hα.ne'] at hlim
  refine hlim.congr' ?_
  filter_upwards [hpos] with i hi
  simp only [Function.comp_apply, smul_eq_mul]
  have h := power_increment_integral zero_lt_one hi hα
  rw [Real.one_rpow] at h
  rw [h]
  unfold normalizedPowerIncrement
  field_simp [hi.ne', hα.ne']

theorem ca_clean_width_factorization {a : ℕ → ℕ} (ha : CATailEnumeration a)
    {i p : ℕ} {α : ℝ} (hα : 0 < α) (hp : Nat.Prime p) (hstep : a (i + 1) = a i * p) :
    caX α a (i + 1) - caX α a i =
      Real.log (p : ℝ) * α * Real.log (a i : ℝ) ^ (α - 1) *
        normalizedPowerIncrement α (Real.log (p : ℝ) / Real.log (a i : ℝ)) := by
  have ha1 : 1 < a i := by have := (tail_state_allowed ha i).2; omega
  have ht := Real.log_pos (show 1 < (a i : ℝ) by exact_mod_cast ha1)
  have hd := Real.log_pos (show 1 < (p : ℝ) by exact_mod_cast hp.one_lt)
  change X α (a (i + 1)) - X α (a i) = _
  rw [hstep, X_mul α (by omega : 0 < a i) hp.pos]
  change (Real.log (a i : ℝ) + Real.log (p : ℝ)) ^ α - Real.log (a i : ℝ) ^ α = _
  rw [power_increment_integral ht hd hα, avgDerivative_factorization ht hd, mul_assoc]
  ring

/-- The horizontal width of a fresh-prime edge has the same first-order
scale throughout a fixed clean window. All three ratios refer to the
actual base-state logarithms and the primes of the two edges. -/
theorem tendsto_ca_clean_width_ratio {ι : Type*} {l : Filter ι} {a : ℕ → ℕ}
    (ha : CATailEnumeration a) {α : ℝ} (hα : 0 < α) {i j p q : ι → ℕ}
    (hp : ∀ t, Nat.Prime (p t)) (hq : ∀ t, Nat.Prime (q t))
    (hstep : ∀ t, a (i t + 1) = a (i t) * p t)
    (hstep' : ∀ t, a (j t + 1) = a (j t) * q t)
    (hlogp : Tendsto (fun t => Real.log (p t : ℝ) / Real.log (a (i t) : ℝ)) l (𝓝 0))
    (hlogpq : Tendsto (fun t => Real.log (q t : ℝ) / Real.log (p t : ℝ)) l (𝓝 1))
    (hstate : Tendsto (fun t => Real.log (a (j t) : ℝ) / Real.log (a (i t) : ℝ)) l (𝓝 1)) :
    Tendsto (fun t => (caX α a (j t + 1) - caX α a (j t)) /
      (caX α a (i t + 1) - caX α a (i t))) l (𝓝 1) := by
  let d (t : ι) := Real.log (p t : ℝ)
  let e (t : ι) := Real.log (q t : ℝ)
  let u (t : ι) := Real.log (a (i t) : ℝ)
  let v (t : ι) := Real.log (a (j t) : ℝ)
  have hd (t : ι) : 0 < d t := Real.log_pos (by exact_mod_cast (hp t).one_lt)
  have he (t : ι) : 0 < e t := Real.log_pos (by exact_mod_cast (hq t).one_lt)
  have hbase (n : ℕ) : 0 < Real.log (a n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < a n by have := (tail_state_allowed ha n).2; omega))
  have hu (t : ι) : 0 < u t := hbase (i t)
  have hv (t : ι) : 0 < v t := hbase (j t)
  have hqv : Tendsto (fun t => e t / v t) l (𝓝 0) := by
    have h := (hlogpq.mul hlogp).div hstate one_ne_zero
    simp only [one_mul, zero_div] at h
    refine h.congr (fun t => ?_)
    change (e t / d t * (d t / u t)) / (v t / u t) = e t / v t
    field_simp [(hd t).ne', (hu t).ne', (hv t).ne']
  have hn := tendsto_normalizedPowerIncrement_one hα hlogp
    (Eventually.of_forall fun t => div_pos (hd t) (hu t))
  have hn' := tendsto_normalizedPowerIncrement_one hα hqv
    (Eventually.of_forall fun t => div_pos (he t) (hv t))
  have hpw := (Real.continuousAt_rpow_const 1 (α - 1) (Or.inl one_ne_zero)).tendsto.comp hstate
  simp only [Real.one_rpow, Function.comp_def] at hpw
  have h := (hlogpq.mul hpw).mul (hn'.div hn one_ne_zero)
  simp only [one_mul, div_one] at h
  refine h.congr (fun t => ?_)
  rw [ca_clean_width_factorization ha hα (hq t) (hstep' t),
    ca_clean_width_factorization ha hα (hp t) (hstep t)]
  change e t / d t * (v t / u t) ^ (α - 1) *
      (normalizedPowerIncrement α (e t / v t) / normalizedPowerIncrement α (d t / u t)) =
    e t * α * v t ^ (α - 1) * normalizedPowerIncrement α (e t / v t) /
      (d t * α * u t ^ (α - 1) * normalizedPowerIncrement α (d t / u t))
  rw [Real.div_rpow (hv t).le (hu t).le]
  have hnorm := avgDerivative_pos zero_lt_one (div_pos (hd t) (hu t)) hα
  change 0 < normalizedPowerIncrement α (d t / u t) at hnorm
  field_simp [(hd t).ne', hα.ne', (Real.rpow_pos_of_pos (hu t) _).ne', hnorm.ne']

/-- First-order convergence of actual weighted secants along a convergent
finite array of scaled log slopes. -/
theorem tendsto_log_weighted_exp_mean_div {ι κ : Type*} {l : Filter κ}
    (F : Finset ι) (hF : F.Nonempty) {w b : κ → ι → ℝ} {a : ι → ℝ} {h : κ → ℝ}
    (hw : ∀ i ∈ F, Tendsto (fun j => w j i) l (𝓝 1))
    (hb : ∀ i ∈ F, Tendsto (fun j => b j i) l (𝓝 (a i)))
    (hh : Tendsto h l (𝓝 0)) (hpos : ∀ᶠ j in l, 0 < h j) :
    Tendsto (fun j => Real.log ((∑ i ∈ F, w j i * Real.exp (h j * b j i)) /
        (∑ i ∈ F, w j i)) / h j) l (𝓝 ((∑ i ∈ F, a i) / F.card)) := by
  classical
  have hwpos : ∀ᶠ j in l, ∀ i ∈ F, 0 < w j i :=
    (Filter.eventually_all_finset F).mpr fun i hi => (hw i hi).eventually (Ioi_mem_nhds zero_lt_one)
  let Good (j : κ) := (∀ i ∈ F, 0 < w j i) ∧ 0 < h j
  let H (j : κ) (t : ℝ) := t ∈ Ioo 0 (h j) ∧
    Real.log ((∑ i ∈ F, w j i * Real.exp (h j * b j i)) / (∑ i ∈ F, w j i)) / h j =
      (∑ i ∈ F, w j i * Real.exp (t * b j i) * b j i) /
        (∑ i ∈ F, w j i * Real.exp (t * b j i))
  have hchoose (j : κ) (hj : Good j) : ∃ t, H j t :=
    log_weighted_exp_mean_eq_derivative F hF (w j) (b j) hj.1 hj.2
  let t (j : κ) := if hj : Good j then Classical.choose (hchoose j hj) else 0
  have heq : ∀ᶠ j in l, H j (t j) := by
    filter_upwards [hwpos, hpos] with j hwj hhj
    have hj : Good j := ⟨hwj, hhj⟩
    simpa only [t, dite_eq_left hj] using Classical.choose_spec (hchoose j hj)
  have ht : Tendsto t l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      (heq.mono fun _ hj => hj.1.1.le) (heq.mono fun _ hj => hj.1.2.le)
  have hweights (i : ι) (hi : i ∈ F) :
      Tendsto (fun j => w j i * Real.exp (t j * b j i)) l (𝓝 1) := by
    simpa only [Function.comp_apply, zero_mul, Real.exp_zero, mul_one] using
      (hw i hi).mul (Real.continuous_exp.continuousAt.tendsto.comp (ht.mul (hb i hi)))
  have hnum := tendsto_finsetSum F (fun i hi => (hweights i hi).mul (hb i hi))
  have hden := tendsto_finsetSum F hweights
  simp only [one_mul] at hnum
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hden
  have hc : (F.card : ℝ) ≠ 0 := by exact_mod_cast hF.card_ne_zero
  exact (hnum.div hden hc).congr' (heq.mono fun _ hj => hj.2.symm)

/-- A fixed-length chord, rescaled relative to any positive reference slope.
The weights are the horizontal edge widths divided by a common scale. -/
theorem tendsto_scaled_log_secant {ι : Type*} {l : Filter ι} {x y : ℕ → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) {m : ℕ} (hm : 0 < m)
    (u : ι → ℕ) {w s h : ι → ℝ} {a : ℕ → ℝ}
    (hw : ∀ᶠ n in l, 0 < w n) (hs : ∀ᶠ n in l, 0 < s n)
    (hh : Tendsto h l (𝓝 0)) (hpos : ∀ᶠ n in l, 0 < h n)
    (hwidth : ∀ j < m, Tendsto (fun n => (x (u n + j + 1) - x (u n + j)) / w n) l (𝓝 1))
    (hlog : ∀ j < m, Tendsto (fun n => Real.log (edgeSlope x y (u n + j) / s n) / h n)
      l (𝓝 (a j))) :
    Tendsto (fun n => Real.log (secant x y (u n) (u n + m) / s n) / h n) l
      (𝓝 ((∑ j ∈ Finset.range m, a j) / m)) := by
  let F := Finset.range m
  let W (n : ι) (j : ℕ) := (x (u n + j + 1) - x (u n + j)) / w n
  let B (n : ι) (j : ℕ) := Real.log (edgeSlope x y (u n + j) / s n) / h n
  have hF : F.Nonempty := Finset.nonempty_range_iff.mpr hm.ne'
  have hlim := tendsto_log_weighted_exp_mean_div (w := W) (b := B) F hF
    (fun j hj => hwidth j (Finset.mem_range.mp hj))
    (fun j hj => hlog j (Finset.mem_range.mp hj)) hh hpos
  simp only [F, Finset.card_range] at hlim
  refine hlim.congr' ?_
  filter_upwards [hw, hs, hpos] with n hwn hsn hhn
  have he (j : ℕ) : Real.exp (h n * B n j) = edgeSlope x y (u n + j) / s n := by
    dsimp only [B]
    rw [mul_comm (h n), div_mul_cancel₀ _ hhn.ne']
    exact Real.exp_log (div_pos (secant_pos hx hy (Nat.lt_succ_self (u n + j))) hsn)
  simp only [he, W]
  congr 2
  rw [secant_eq_width_weighted hx (Nat.lt_add_of_pos_right hm), Finset.sum_Ico_eq_sum_range,
    Nat.add_sub_cancel_left]
  have hwidthsum : (∑ j ∈ F, (x (u n + j + 1) - x (u n + j))) = x (u n + m) - x (u n) := by
    simpa only [F, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, add_comm _ (u n)] using
      sum_Ico_slope_differences x (Nat.le_add_right (u n) m)
  rw [show (∑ j ∈ F, (x (u n + j + 1) - x (u n + j)) / w n) =
      (x (u n + m) - x (u n)) / w n by rw [← Finset.sum_div, hwidthsum]]
  rw [show (∑ j ∈ F, (x (u n + j + 1) - x (u n + j)) / w n *
      (edgeSlope x y (u n + j) / s n)) =
      (∑ j ∈ F, (x (u n + j + 1) - x (u n + j)) * edgeSlope x y (u n + j)) /
        (w n * s n) by simp_rw [div_mul_div_comm, Finset.sum_div]]
  have hdx : 0 < x (u n + m) - x (u n) := sub_pos.mpr (hx (Nat.lt_add_of_pos_right hm))
  simp only [F]
  field_simp [hwn.ne', hsn.ne', hdx.ne']

private theorem scaledLeftSecantInf_eq {x y : ℕ → ℝ} (hx : StrictMono x) (hy : StrictMono y)
    (R u : ℕ) {s h : ℝ} (hs : 0 < s) (hh : 0 < h) :
    Real.log (localLeftSecantInf x y R (u + (R + 1)) / s) / h =
      Finset.univ.inf' (Finset.univ_nonempty (α := Fin (R + 1)))
        (fun j => Real.log (secant x y (u + j.val) (u + (R + 1)) / s) / h) := by
  let d (j : Fin (R + 1)) := secant x y (u + j.val) (u + (R + 1))
  have hd (j : Fin (R + 1)) : 0 < d j := secant_pos hx hy (by have := j.isLt; omega)
  obtain ⟨j, hj, hjmin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty d
  have hmin (k : Fin (R + 1)) : d j ≤ d k := hjmin ▸ Finset.inf'_le d (Finset.mem_univ k)
  have hL : localLeftSecantInf x y R (u + (R + 1)) = d j := by
    apply IsLeast.csInf_eq
    refine ⟨⟨u + j.val, ⟨by omega, by have := j.isLt; omega⟩, rfl⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    let k : Fin (R + 1) := ⟨v - u, by have := hv.2; omega⟩
    have hv' : u + k.val = v := by have := hv.1; dsimp [k]; omega
    simpa only [d, hv'] using hmin k
  rw [hL]
  apply le_antisymm
  · apply Finset.le_inf'
    intro k _
    exact div_le_div_of_nonneg_right (Real.log_le_log (div_pos (hd j) hs)
      (div_le_div_of_nonneg_right (hmin k) hs.le)) hh.le
  · exact Finset.inf'_le _ hj

private theorem scaledRightSecantSup_eq {x y : ℕ → ℝ} (hx : StrictMono x) (hy : StrictMono y)
    (R i : ℕ) {s h : ℝ} (hs : 0 < s) (hh : 0 < h) :
    Real.log (localRightSecantSup x y R i / s) / h =
      Finset.univ.sup' (Finset.univ_nonempty (α := Fin (R + 1)))
        (fun j => Real.log (secant x y i (i + (j.val + 1)) / s) / h) := by
  let d (j : Fin (R + 1)) := secant x y i (i + (j.val + 1))
  have hd (j : Fin (R + 1)) : 0 < d j := secant_pos hx hy (by omega)
  obtain ⟨j, hj, hjmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty d
  have hmax (k : Fin (R + 1)) : d k ≤ d j := hjmax ▸ Finset.le_sup' d (Finset.mem_univ k)
  have hR : localRightSecantSup x y R i = d j := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨i + (j.val + 1), ⟨by omega, by have := j.isLt; omega⟩, rfl⟩, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    let k : Fin (R + 1) := ⟨v - i - 1, by have := hv.2; omega⟩
    have hv' : i + (k.val + 1) = v := by have := hv.1; dsimp [k]; omega
    simpa only [d, hv'] using hmax k
  rw [hR]
  apply le_antisymm
  · exact Finset.le_sup' (fun k => Real.log (d k / s) / h) hj
  · rw [Finset.sup'_le_iff]
    intro k _
    exact div_le_div_of_nonneg_right (Real.log_le_log (div_pos (hd k) hs)
      (div_le_div_of_nonneg_right (hmax k) hs.le)) hh.le

/-- A fixed genuine geometry window converges to the unit-width margin
when its width ratios and its scaled log edges converge. The origin of the
window is `u`; the central vertex is `u + R + 1`. -/
theorem tendsto_localSignedSupportingMargin_of_log_edges {ι : Type*} {l : Filter ι}
    {x y : ℕ → ℝ} (hx : StrictMono x) (hy : StrictMono y) (R : ℕ) (u : ι → ℕ)
    {w s h : ι → ℝ} {a : ℕ → ℝ} (hw : ∀ᶠ n in l, 0 < w n) (hs : ∀ᶠ n in l, 0 < s n)
    (hh : Tendsto h l (𝓝 0)) (hpos : ∀ᶠ n in l, 0 < h n)
    (hscale : Tendsto (fun n => ((u n + (R + 1) : ℕ) : ℝ) * h n) l (𝓝 1))
    (hwidth : ∀ j < 2 * (R + 1), Tendsto (fun n => (x (u n + j + 1) - x (u n + j)) / w n) l (𝓝 1))
    (hlog : ∀ j < 2 * (R + 1), Tendsto (fun n => Real.log (edgeSlope x y (u n + j) / s n) / h n)
      l (𝓝 (a j))) :
    Tendsto (fun n => localSignedSupportingMargin x y R (u n + (R + 1))) l
      (𝓝 (Finset.univ.inf' (Finset.univ_nonempty (α := Fin (R + 1)))
          (fun j => (∑ k ∈ Finset.range (R + 1 - j.val), a (j.val + k)) / (R + 1 - j.val : ℕ)) -
        Finset.univ.sup' (Finset.univ_nonempty (α := Fin (R + 1)))
          (fun j => (∑ k ∈ Finset.range (j.val + 1), a (R + 1 + k)) / (j.val + 1 : ℕ)))) := by
  let n₀ (n : ι) := u n + (R + 1)
  let SL (n : ι) (j : Fin (R + 1)) := Real.log (secant x y (u n + j.val) (n₀ n) / s n) / h n
  let SR (n : ι) (j : Fin (R + 1)) := Real.log (secant x y (n₀ n) (n₀ n + (j.val + 1)) / s n) / h n
  let L (j : Fin (R + 1)) := (∑ k ∈ Finset.range (R + 1 - j.val), a (j.val + k)) / (R + 1 - j.val : ℕ)
  let D (j : Fin (R + 1)) := (∑ k ∈ Finset.range (j.val + 1), a (R + 1 + k)) / (j.val + 1 : ℕ)
  have hl (j : Fin (R + 1)) : Tendsto (fun n => SL n j) l (𝓝 (L j)) := by
    have hj := j.isLt
    simpa only [SL, L, n₀, add_assoc, Nat.add_sub_cancel' hj.le] using
      tendsto_scaled_log_secant (l := l) hx hy (show 0 < R + 1 - j.val by omega)
        (fun n => u n + j.val) (a := fun k => a (j.val + k)) hw hs hh hpos
        (fun k hk => by simpa only [add_assoc] using hwidth (j.val + k) (by omega))
        (fun k hk => by simpa only [add_assoc] using hlog (j.val + k) (by omega))
  have hr (j : Fin (R + 1)) : Tendsto (fun n => SR n j) l (𝓝 (D j)) := by
    have hj := j.isLt
    exact tendsto_scaled_log_secant (l := l) hx hy (Nat.succ_pos j.val) n₀
      (a := fun k => a (R + 1 + k)) hw hs hh hpos
      (fun k hk => by simpa only [n₀, add_assoc] using hwidth (R + 1 + k) (by omega))
      (fun k hk => by simpa only [n₀, add_assoc] using hlog (R + 1 + k) (by omega))
  have hSL' := (Continuous.finset_inf'_apply (s := Finset.univ) Finset.univ_nonempty
    (fun j _ => continuous_apply (A := fun _ : Fin (R + 1) => ℝ) j)).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr hl)
  have hSR' := (Continuous.finset_sup'_apply (s := Finset.univ) Finset.univ_nonempty
    (fun j _ => continuous_apply (A := fun _ : Fin (R + 1) => ℝ) j)).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr hr)
  have hlim := hscale.mul (hSL'.sub hSR')
  simp only [one_mul, Function.comp_apply] at hlim
  refine hlim.congr' ?_
  filter_upwards [hs, hpos] with n hsn hhn
  simp only [SL, SR, n₀, ← scaledLeftSecantInf_eq hx hy R (u n) hsn hhn,
    ← scaledRightSecantSup_eq hx hy R (u n + (R + 1)) hsn hhn]
  have hL := localLeftSecantInf_pos hx hy R (u n + R)
  have hR := localRightSecantSup_pos hx hy R (u n + (R + 1))
  rw [Real.log_div (by simpa only [add_assoc] using hL.ne') hsn.ne',
    Real.log_div hR.ne' hsn.ne', localSignedSupportingMargin]
  field_simp [hhn.ne']
  ring

end

end CAFrequency
