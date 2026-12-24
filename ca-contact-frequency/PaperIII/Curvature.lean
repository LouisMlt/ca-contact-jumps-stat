import PaperIII.Margins
import CAFrequency.CAThresholdScales

open Filter Set CAFrequency FixedLevelFaithful
open scoped Topology
namespace PaperIII
noncomputable section

def start := Real.log 55440
def time (a : ℕ → ℕ) (i : ℕ) := Real.log (a i : ℝ)
def abscissa (f : ℝ → ℝ) (a : ℕ → ℕ) (i : ℕ) := f (time a i)
def curvature (f : ℝ → ℝ) (t : ℝ) := -t * deriv (deriv f) t / deriv f t

/-- Only the comparison ray is used. At its left endpoint continuity suffices. -/
structure Regular (f : ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ 2 f (Ici start)
  pos : ∀ t > start, 0 < deriv f t

variable {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ} {k : ℕ} {f : ℝ → ℝ}

theorem time_ge (ha : CATailEnumeration a) (i : ℕ) : start ≤ time a i :=
  Real.log_le_log (by norm_num) (by exact_mod_cast (tail_state_allowed ha i).2)

theorem start_pos : 0 < start := Real.log_pos (by norm_num)

theorem time_strict (ha : CATailEnumeration a) : StrictMono (time a) := by
  intro i j hij
  exact Real.log_lt_log (by exact_mod_cast (show 0 < a i by
    have := (tail_state_allowed ha i).2; omega)) (by exact_mod_cast ha.strictMono hij)

theorem Regular.mono (hf : Regular f) : StrictMonoOn f (Ici start) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici _) hf.smooth.continuousOn ?_
  rw [interior_Ici]
  exact hf.pos

theorem abscissa_strict (ha : CATailEnumeration a) (hf : Regular f) :
    StrictMono (abscissa f a) :=
  fun _ _ h => hf.mono (time_ge ha _) (time_ge ha _) (time_strict ha h)

theorem Regular.D (hf : Regular f) {x : ℝ} (hx : start < x) :
    HasDerivAt f (deriv f x) x :=
  (differentiableAt_of_deriv_ne_zero (hf.pos x hx).ne').hasDerivAt

theorem Regular.logD (hf : Regular f) {x : ℝ} (hx : start < x) :
    HasDerivAt (fun t => Real.log (deriv f t)) (deriv (deriv f) x / deriv f x) x := by
  have hc : ContDiffOn ℝ 1 (deriv f) (Ioi start) :=
    (hf.smooth.mono Ioi_subset_Ici_self).deriv_of_isOpen isOpen_Ioi (by norm_num)
  exact ((hc.contDiffAt (Ioi_mem_nhds hx)).differentiableAt_one.hasDerivAt).log
    (hf.pos x hx).ne'

theorem logD_change (hf : Regular f) {u v : ℝ} (hu : start < u) (huv : u < v) :
    ∃ c ∈ Ioo u v, Real.log (deriv f v) - Real.log (deriv f u) =
      -curvature f c * (Real.log v - Real.log u) := by
  obtain ⟨c, hc, h⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (fun t => Real.log (deriv f t)) (fun t => deriv (deriv f) t / deriv f t) huv
    (fun x hx => (hf.logD (hu.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => hf.logD (hu.trans hx.1)) Real.log (fun x => x⁻¹)
    (fun x hx => (Real.continuousAt_log (start_pos.trans (hu.trans_le hx.1)).ne').continuousWithinAt)
    (fun x hx => Real.hasDerivAt_log (start_pos.trans (hu.trans hx.1)).ne')
  refine ⟨c, hc, ?_⟩
  have hc0 := (start_pos.trans (hu.trans hc.1)).ne'
  rw [← div_eq_mul_inv, eq_div_iff hc0] at h
  unfold curvature
  rw [← h]
  ring

theorem log_slope_change (ha : CATailEnumeration a) (hf : Regular f) (hk : 0 < k) (i : ℕ) :
    ∃ v ∈ Ioo (time a i) (time a (i+1)),
    Real.log (edgeSlope (abscissa f a) (caY k a) i) =
      Real.log (caSlope k 1 a i) - Real.log (deriv f v) := by
  have ht := time_strict ha (Nat.lt_succ_self i)
  obtain ⟨v,hv,he⟩ := exists_hasDerivAt_eq_slope f (deriv f) ht
    (hf.smooth.continuousOn.mono (fun _ hx => (time_ge ha i).trans hx.1))
    (fun _ hx => hf.D ((time_ge ha i).trans_lt hx.1))
  have hd := hf.pos v ((time_ge ha i).trans_lt hv.1)
  have hc : caX 1 a = time a := by ext j; simp [caX, X, time]
  have hs : 0 < caSlope k 1 a i :=
    secant_pos (caX_strictMono ha zero_lt_one) (caY_strictMono ha hk) (Nat.lt_succ_self i)
  refine ⟨v, hv, ?_⟩
  rw [← Real.log_div hs.ne' hd.ne', he, caSlope, hc]
  unfold edgeSlope secant abscissa
  rw [div_div_div_cancel_right₀ (sub_pos.mpr ht).ne']

private theorem idx_top : Tendsto caIndexLog atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_atTop_mono
    (fun n : ℕ => show (n : ℝ) ≤ (n : ℝ) + 2 by linarith) tendsto_natCast_atTop_atTop)

private theorem idx_bound {m j : ℕ} (hm : m ≤ j) (hj : j ≤ 2*m+1) :
    0 ≤ caIndexLog j - caIndexLog m ∧ caIndexLog j - caIndexLog m ≤ 1 := by
  have h : (m:ℝ) ≤ j := by exact_mod_cast hm
  have h' : (j:ℝ) ≤ 2*m+1 := by exact_mod_cast hj
  unfold caIndexLog
  refine ⟨sub_nonneg.mpr (Real.log_le_log (by positivity) (by linarith)), ?_⟩
  rw [← Real.log_div (by positivity) (by positivity)]
  exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by
    rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; linarith)

theorem slow_limit {s : ℕ → ℝ} {c : ℝ} (hs : Tendsto s atTop (𝓝 c)) : Slow s := by
  intro ε he
  obtain ⟨J,hJ⟩ := Metric.tendsto_atTop.mp hs (ε/2) (by positivity)
  filter_upwards [eventually_ge_atTop J] with m hm j hj _
  rw [← Real.dist_eq]
  exact (dist_triangle_right _ _ _).trans (by linarith [hJ m hm, hJ j (hm.trans hj)])

theorem Slow.sub {s t : ℕ → ℝ} (hs : Slow s) (ht : Slow t) :
    Slow (fun i => s i - t i) := by
  intro ε he
  filter_upwards [hs (ε/2) (by positivity), ht (ε/2) (by positivity)] with m h g j hj hj'
  obtain ⟨a,b⟩ := abs_le.mp (h j hj hj')
  obtain ⟨c,d⟩ := abs_le.mp (g j hj hj')
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem slow_log_idx (b : ℝ) : Slow (fun i => b * Real.log (caIndexLog i)) := by
  intro ε he
  have h := (tendsto_inv_atTop_zero.comp idx_top).const_mul |b|
  rw [mul_zero] at h
  filter_upwards [h.eventually (Iio_mem_nhds he), idx_top.eventually_gt_atTop 0]
    with m hm hm0 j hj hj'
  obtain ⟨hl,hu⟩ := idx_bound hj hj'
  have hj0 := hm0.trans_le (sub_nonneg.mp hl)
  rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hm0 (sub_nonneg.mp hl)))]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg b))
    (show |b| * (caIndexLog m)⁻¹ ≤ ε from le_of_lt hm)
  rw [← Real.log_div hj0.ne' hm0.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hj0 hm0)).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ hm0, add_mul, inv_mul_cancel₀ hm0.ne']
  linarith

theorem Slow.add {s t : ℕ → ℝ} (hs : Slow s) (ht : Slow t) :
    Slow (fun i => s i + t i) := by
  intro ε he
  filter_upwards [hs (ε/2) (by positivity), ht (ε/2) (by positivity)] with m h g j hj hj'
  obtain ⟨a,b⟩ := abs_le.mp (h j hj hj')
  obtain ⟨c,d⟩ := abs_le.mp (g j hj hj')
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem time_top (ha : CATailEnumeration a) : Tendsto (time a) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ha.strictMono.tendsto_atTop)

private theorem slow_intermediate (ha : CATailEnumeration a) (sc : CAThresholdScales a z γ)
    {v : ℕ → ℝ} (hv : ∀ i, v i ∈ Ioo (time a i) (time a (i+1))) :
    Slow (fun i => Real.log (v i) - caIndexLog i) := by
  have he : Tendsto (fun i => Real.log (time a i) - Real.log (z i)) atTop (𝓝 0) := by
    simpa only [sub_self] using (sc.abscissa.sub sc.threshold).congr
      (show ∀ i, _ = Real.log (time a i) - Real.log (z i) from fun i => by dsimp [time]; ring)
  have he' := (he.comp (tendsto_add_atTop_nat 1)).add (tendsto_logThreshold_succ_sub sc)
  rw [add_zero] at he'
  have ht : Tendsto (fun i => Real.log (v i) - Real.log (z i)) atTop (𝓝 0) := by
    refine he.squeeze he' ?_ ?_
    · exact fun i => sub_le_sub_right (Real.log_le_log (start_pos.trans_le (time_ge ha i)) (hv i).1.le) _
    · intro i
      simp only [Function.comp_apply, sub_add_sub_cancel]
      exact sub_le_sub_right (Real.log_le_log (start_pos.trans ((time_ge ha i).trans_lt (hv i).1)) (hv i).2.le) _
  have hl := (ht.add sc.threshold)
  rw [add_zero] at hl
  have h := (slow_limit hl).add (slow_log_idx 1)
  convert h using 1
  ext i
  ring

private theorem slow_logD (ha : CATailEnumeration a) (hf : Regular f)
    (hc : Tendsto (curvature f) atTop (𝓝 1)) {v : ℕ → ℝ}
    (hv : ∀ i, v i ∈ Ioo (time a i) (time a (i+1)))
    (hs : Slow (fun i => Real.log (v i) - caIndexLog i)) :
    Slow (fun i => Real.log (deriv f (v i)) + Real.log (v i)) := by
  intro ε he
  obtain ⟨A,hA⟩ := Metric.tendsto_atTop.mp hc (ε/2) (by positivity)
  filter_upwards [(time_top ha).eventually_ge_atTop A, hs 1 zero_lt_one] with m hm h j hj hj'
  rcases hj.eq_or_lt with rfl | hj
  · simpa using he.le
  have hv0 := (time_ge ha m).trans_lt (hv m).1
  have hvj := ((hv m).2.trans_le ((time_strict ha).monotone hj)).trans (hv j).1
  obtain ⟨c,hc',hD⟩ := logD_change hf hv0 hvj
  have hk := hA c (hm.trans ((hv m).1.trans hc'.1).le)
  rw [Real.dist_eq, abs_lt] at hk
  have hg := (abs_le.mp (h j hj.le hj')).2
  have hl := Real.log_le_log (start_pos.trans hv0) hvj.le
  have hu : Real.log (v j) - Real.log (v m) ≤ 2 := by linarith [(idx_bound hj.le hj').2]
  rw [add_sub_add_comm, hD, show -curvature f c * (Real.log (v j) - Real.log (v m)) +
    (Real.log (v j) - Real.log (v m)) =
    (1 - curvature f c) * (Real.log (v j) - Real.log (v m)) by ring, abs_mul,
    abs_of_nonneg (sub_nonneg.mpr hl)]
  exact (mul_le_mul (abs_le.mpr ⟨by linarith, by linarith⟩ : |1 - curvature f c| ≤ ε/2)
    hu (sub_nonneg.mpr hl) (by positivity)).trans_eq (by ring)

/-- Equation (12) in anchored form, on every edge of the numerical enumeration. -/
theorem critical_slow (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (sc : CAThresholdScales a z γ) (hk : 0 < k) (hf : Regular f)
    (hc : Tendsto (curvature f) atTop (𝓝 1)) :
    Slow (fun i => Real.log (edgeSlope (abscissa f a) (caY k a) i)) := by
  choose v hv he using log_slope_change ha hf hk
  have hv' := slow_intermediate ha sc hv
  have hbase := ca_log_slope_asymptotic_of_threshold_scales hk zero_lt_one ha hz sc
  have h := ((((slow_limit hbase).add (slow_log_idx ((k:ℝ)-1-1))).add hv').sub
    (slow_logD ha hf hc hv hv')).add
    (slow_limit (tendsto_const_nhds (x := Real.log ((k:ℝ)/1) + k*γ)))
  convert h using 1
  ext i
  rw [he i]
  unfold logarithmicSlopeProfile caIndexLog
  ring

/-- Paper III Lemma 6, with Paper II's classical scale inputs. -/
theorem critical_margin_collapse (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (sc : CAThresholdScales a z γ) (hk : 0 < k) (hf : Regular f)
    (hc : Tendsto (curvature f) atTop (𝓝 1)) :
    Tendsto (prefixMean (margin (abscissa f a) (caY k a))) atTop (𝓝 0) :=
  mean_margin_zero (abscissa_strict ha hf) (caY_strictMono ha hk) (critical_slow ha hz sc hk hf hc)

end
end PaperIII
