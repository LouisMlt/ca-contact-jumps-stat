import PaperIII.RobinCofinality
import PaperIII.TieExclusion

/-! Proposition 2, including the intercept of every unrestricted support
and uniqueness at every member of the restricted family. -/
open Filter Set CAFrequency FixedLevelFaithful
open scoped Topology
namespace PaperIII
noncomputable section

private theorem strictConcave_comp_of_mapsTo {s t : Set ℝ} {f g : ℝ → ℝ}
    (hf : StrictConcaveOn ℝ s f) (hg : ConcaveOn ℝ t g)
    (hm : StrictMonoOn g t) (hmap : MapsTo f s t) :
    StrictConcaveOn ℝ s (g ∘ f) := by
  refine ⟨hf.1,fun x hx y hy hxy u v hu hv huv => ?_⟩
  exact (hg.2 (hmap hx) (hmap hy) hu.le hv.le huv).trans_lt
    (hm (hg.1 (hmap hx) (hmap hy) hu.le hv.le huv)
      (hmap (hf.1 hx hy hu.le hv.le huv)) (hf.2 hx hy hxy hu hv huv))

theorem strictConcave_log_log :
    StrictConcaveOn ℝ (Ici start) (fun t => Real.log (Real.log t)) :=
  strictConcave_comp_of_mapsTo
    (strictConcaveOn_log_Ioi.subset (fun _ hx => start_pos.trans_le hx) (convex_Ici _))
    strictConcaveOn_log_Ioi.concaveOn Real.strictMonoOn_log
    (fun _ ht => zero_lt_one.trans (log_gt_one_on_tail ht))

private theorem strictConcave_const_mul {s : Set ℝ} {g : ℝ → ℝ} {C : ℝ}
    (hg : StrictConcaveOn ℝ s g) (hC : 0 < C) :
    StrictConcaveOn ℝ s (fun t => C*g t) := by
  refine ⟨hg.1,fun x hx y hy hxy u v hu hv huv => ?_⟩
  have h := mul_lt_mul_of_pos_left (hg.2 hx hy hxy hu hv huv) hC
  simp only [smul_eq_mul] at h ⊢
  linarith only [h, show C*(u*g x+v*g y) = u*(C*g x)+v*(C*g y) by ring]

private theorem log_restricted_line {A B s₀ : ℝ}
    (hA : 0 < A) (hB : 0 ≤ B) (hpos : 0 < A*Real.exp s₀-B) :
    ConcaveOn ℝ (Ici s₀) (fun s => Real.log (A*Real.exp s-B)) ∧
      StrictMonoOn (fun s => Real.log (A*Real.exp s-B)) (Ici s₀) := by
  let d (s : ℝ) := A*Real.exp s-B
  have hd : StrictMono d := fun _ _ h => sub_lt_sub_right (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr h) hA) _
  have hdpos (s : ℝ) (hs : s ∈ Ici s₀) : 0 < d s := hpos.trans_le (hd.monotone hs)
  have hD (s : ℝ) (hs : s ∈ Ici s₀) : HasDerivAt (fun x => Real.log (d x)) (A*Real.exp s/d s) s :=
    (((Real.hasDerivAt_exp s).const_mul A).sub_const B).log (hdpos s hs).ne'
  refine ⟨?_,fun s hs t _ hst => Real.log_lt_log (hdpos s hs) (hd hst)⟩
  apply AntitoneOn.concaveOn_of_deriv (convex_Ici _)
  · exact fun s hs => (hD s hs).continuousAt.continuousWithinAt
  · exact fun s hs => (hD s (interior_subset hs)).differentiableAt.differentiableWithinAt
  · intro s hs t ht hst
    have hs' := interior_subset hs
    have ht' := interior_subset ht
    rw [(hD s hs').deriv,(hD t ht').deriv]
    have he (x : ℝ) (hx : x ∈ Ici s₀) : A*Real.exp x/d x = 1+B/d x := by
      rw [eq_comm, ← div_self (hdpos x hx).ne', ← add_div]
      dsimp [d]
      ring
    rw [he s hs', he t ht']
    linarith only [div_le_div_of_nonneg_left hB (hdpos s hs') (hd.monotone hst)]

theorem ca_max_preserving_unique {a : ℕ → ℕ} {z : ℕ → ℝ} {k i : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z) (hk : 0 < k)
    (hi : maxPreservingContact (abscissa (robinPower k) a) (caY k a) i) :
    ∃ ε, UniqueCAMax ε (a i) := by
  obtain ⟨hi,A,hA,B,hB,hline,heq⟩ := hi
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  let K := (k : ℝ)
  have hK : 0 < K := Nat.cast_pos.mpr hk
  let f₀ (t : ℝ) := K*Real.log (Real.log t)
  let h (s : ℝ) := Real.log (A*Real.exp s-B)
  let g (t : ℝ) := K⁻¹*h (f₀ t)
  have hρ (j : ℕ) : 0 < rho (a j) := rho_pos ((tail_state_allowed ha j).1.choose_spec.1)
  have hexp (t : ℝ) (ht : start ≤ t) : Real.exp (f₀ t) = robinPower k t := by
    have hu := zero_lt_one.trans (log_gt_one_on_tail ht)
    simp only [f₀,K,robinPower,mul_comm (k : ℝ), ← Real.rpow_def_of_pos hu, Real.rpow_natCast]
  have hstart : time a 0 = start := by unfold time start; rw [ha.reference]; norm_num
  have hpos : 0 < A*Real.exp (f₀ start)-B := by
    rw [← hstart, hexp _ (time_ge ha 0)]
    exact (pow_pos (hρ 0) k).trans_le (hline 0)
  have hmono : MonotoneOn f₀ (Ici start) := by
    intro x hx y _ hxy
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (zero_lt_one.trans (log_gt_one_on_tail hx))
        (Real.log_le_log (start_pos.trans_le hx) hxy)) hK.le
  obtain ⟨hh,hmono'⟩ := log_restricted_line hA hB hpos
  refine unique_of_strictConcave_log_bound ha hz (g := g) ?_ ?_ ?_
  · exact strictConcave_const_mul (strictConcave_comp_of_mapsTo
      (strictConcave_const_mul strictConcave_log_log hK) hh hmono'
      (fun x hx => hmono (mem_Ici.mpr le_rfl) hx hx)) (inv_pos.mpr hK)
  · intro j
    have hposj : 0 < A*robinPower k (time a j)-B :=
      (pow_pos (hρ j) k).trans_le (hline j)
    have hl := Real.log_le_log (pow_pos (hρ j) k) (hline j)
    change Real.log (rho (a j)^k) ≤ Real.log (A*robinPower k (time a j)-B) at hl
    rw [Real.log_pow] at hl
    unfold g h
    rw [hexp _ (time_ge ha j), ← div_eq_inv_mul]
    exact (le_div_iff₀ hK).mpr (by simpa only [mul_comm] using hl)
  · unfold g h
    rw [hexp _ (time_ge ha _)]
    change rho (a (i+1))^k = A*robinPower k (time a (i+1))-B at heq
    rw [← heq, Real.log_pow, ← mul_assoc, inv_mul_cancel₀ hK.ne', one_mul]

theorem ca_max_preserving_divisibility {a : ℕ → ℕ} {z : ℕ → ℝ} {k i j : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z) (hk : 0 < k)
    (hij : i ≤ j) (hi : maxPreservingContact (abscissa (robinPower k) a) (caY k a) i)
    (hj : maxPreservingContact (abscissa (robinPower k) a) (caY k a) j) : a i ∣ a j :=
  unique_ca_divisibility (ca_max_preserving_unique ha hz hk hi) (ca_max_preserving_unique ha hz hk hj)
    (ha.strictMono.monotone hij)

theorem ca_robin_support_positive_intercept_parameter {a : ℕ → ℕ} {γ s : ℝ} {k i : ℕ}
    (ha : CATailEnumeration a) (hk : 0 < k) (hRobin : StrictRobinOnTail a γ)
    (hdeficit : CARobinDeficitLimit a γ k)
    (hs : Supports (abscissa (robinPower k) a) (caY k a) i s) :
    (Real.exp γ)^k ≤ s ∧ 0 < s*abscissa (robinPower k) a i-caY k a i := by
  let x := abscissa (robinPower k) a
  let y := caY k a
  let L := (Real.exp γ)^k
  have hx : Tendsto x atTop atTop :=
    (tendsto_pow_atTop hk.ne').comp (Real.tendsto_log_atTop.comp (time_top ha))
  have hzero : Tendsto (fun j => y j-L*x j) atTop (𝓝 0) := by
    unfold CARobinDeficitLimit at hdeficit
    simpa only [neg_sub,neg_zero] using hdeficit.neg
  have hsL : L ≤ s := by
    by_contra! h
    have hsTop := ((hx.const_mul_atTop (sub_pos.mpr h)).atTop_add hzero).congr
      (show ∀ j, (L-s)*x j+(y j-L*x j) = y j-s*x j from fun _ => by ring)
    obtain ⟨j,hj⟩ := (hsTop.eventually_gt_atTop (y i-s*x i)).exists
    have ht := hs.2 j
    change y j ≤ y i+(x j-x i)*s at ht
    linarith only [ht,hj,show (x j-x i)*s = s*x j-s*x i by ring]
  have hy : y i < L*x i := by
    have hρ := rho_pos ((tail_state_allowed ha i).1.choose_spec.1)
    simpa only [y,L,x,caY,Y,abscissa,robinPower,mul_pow] using pow_lt_pow_left₀ (hRobin i) hρ.le hk.ne'
  have hx0 : 0 < x i := pow_pos (zero_lt_one.trans (log_gt_one_on_tail (time_ge ha i))) _
  exact ⟨hsL, sub_pos.mpr (hy.trans_le (mul_le_mul_of_nonneg_right hsL hx0.le))⟩

/-- Under the strict Robin comparison every unrestricted support on the
Robin coordinates has strictly negative intercept. -/
theorem ca_robin_hulls_eq {a : ℕ → ℕ} {γ : ℝ} {k i : ℕ}
    (ha : CATailEnumeration a) (hk : 0 < k) (hRobin : StrictRobinOnTail a γ)
    (hdeficit : CARobinDeficitLimit a γ k) :
    maxPreservingContact (abscissa (robinPower k) a) (caY k a) i ↔
      contact (abscissa (robinPower k) a) (caY k a) i := by
  refine ⟨maxPreservingContact_contact,?_⟩
  rintro ⟨hi,s,hs⟩
  obtain ⟨hL,hB⟩ := ca_robin_support_positive_intercept_parameter ha hk hRobin hdeficit hs
  refine ⟨hi,s,(pow_pos (Real.exp_pos γ) k).trans_le hL,_,hB.le,fun j => (hs.2 j).trans_eq ?_,?_⟩
  · ring
  · ring

end
end PaperIII
