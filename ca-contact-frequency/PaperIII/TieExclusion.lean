import PaperIII.Curvature
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Tie exclusion on the full classical CA sequence, as in Lemma 2. -/
open Filter Set CAFrequency FixedLevelFaithful
open scoped Topology
namespace PaperIII
noncomputable section

theorem unique_at_strict_threshold_increase {a : ℕ → ℕ} {z : ℕ → ℝ}
    (hz : SharedThresholdCoordinates a z) {i : ℕ}
    (h : z i < z (i+1)) : ∃ ε, UniqueCAMax ε (a (i+1)) := by
  let l := firstCritical (z i)
  let r := firstCritical (z (i+1))
  have hr : r < l := firstCritical_strictAnti (hz.2.1 i) h
  obtain ⟨ε,hrε,hεl⟩ := exists_between hr
  have hL : GlobalCAMax l (a (i+1)) := (hz.2.2 i).2
  have hR : GlobalCAMax r (a (i+1)) := (hz.2.2 (i+1)).1
  have hε : 0 < ε := hR.2.1.trans hrε
  have unique (n : ℕ) (hn : GlobalCAMax ε n) : n = a (i+1) := by
    rcases lt_trichotomy n (a (i+1)) with hlt | heq | hgt
    · exact (hεl.not_ge (ca_parameter_antitone_all_ties hlt hn hL)).elim
    · exact heq
    · exact (hrε.not_ge (ca_parameter_antitone_all_ties hgt hR hn)).elim
  obtain ⟨n,hn⟩ := exists_globalCAMax hε
  have hM : GlobalCAMax ε (a (i+1)) := unique n hn ▸ hn
  refine ⟨ε,hM,fun m hm he => unique m ⟨hm,hε,fun b hb => ?_⟩⟩
  rw [he]
  exact hM.2.2 b hb

/-- A nonreference contact whose two neighboring edges lie in the
concavity range is a unique classical maximizer. -/
theorem contact_unique_of_concave_triple {a : ℕ → ℕ} {z : ℕ → ℝ} {k i : ℕ}
    {f : ℝ → ℝ} {T : ℝ} (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hk : 0 < k) (hconc : ConcaveOn ℝ (Ici T) f) (hi : T ≤ time a i)
    (hcontact : IsContact (abscissa f a) (caY k a) (i+1)) :
    ∃ ε, UniqueCAMax ε (a (i+1)) := by
  rcases (hz.1 (Nat.le_succ i)).eq_or_lt with he | hlt
  · exfalso
    let t := time a
    let R (j : ℕ) := Real.log (rho (a j))
    let e := firstCritical (z i)
    have ht₁ := time_strict ha (Nat.lt_succ_self i)
    have ht₂ := time_strict ha (Nat.lt_succ_self (i+1))
    have ht := ht₁.trans ht₂
    have hr₁ : R (i+1) - R i = e * (t (i+1) - t i) := ca_threshold_log_increment hz i
    have hr₂ : R (i+2) - R (i+1) = e * (t (i+2) - t (i+1)) := by
      have h := ca_threshold_log_increment hz (i+1)
      rw [← he] at h
      exact h
    have hR : R (i+2) = R i + e * (t (i+2) - t i) := by linarith only [hr₁,hr₂]
    let B := (t (i+1) - t i) / (t (i+2) - t i)
    let A := 1-B
    have hB : 0 < B := div_pos (sub_pos.mpr ht₁) (sub_pos.mpr ht)
    have hA : 0 < A := sub_pos.mpr ((div_lt_one (sub_pos.mpr ht)).mpr
      (sub_lt_sub_right ht₂ _))
    have hAB : A+B = 1 := sub_add_cancel 1 B
    have htc : A*t i+B*t (i+2) = t (i+1) := by
      have hBmul : B * (t (i+2) - t i) = t (i+1) - t i := div_mul_cancel₀ _ (sub_pos.mpr ht).ne'
      calc
        _ = t i + B * (t (i+2) - t i) := by dsimp only [A]; ring
        _ = _ := by rw [hBmul]; ring
    have hRc : A*R i+B*R (i+2) = R (i+1) := by
      calc
        _ = R i + e*(A*t i+B*t (i+2)-t i) := by rw [hR]; dsimp only [A]; ring
        _ = _ := by rw [htc]; linarith only [hr₁]
    have hepos : 0 < e := (hz.2.2 i).1.2.1
    have hRy : R i < R (i+2) := by linarith only [hR, mul_pos hepos (sub_pos.mpr ht)]
    let K := (k : ℝ)
    have hK : 0 < K := Nat.cast_pos.mpr hk
    have hey (j : ℕ) : Real.exp (K*R j) = caY k a j := by
      have h := rho_pos (show 0 < a j from (tail_state_allowed ha j).1.choose_spec.1)
      simp only [K, R, caY, Y, mul_comm (k : ℝ), ← Real.rpow_def_of_pos h, Real.rpow_natCast]
    have hbelow := strictConvexOn_exp.2 (Set.mem_univ (K*R i)) (Set.mem_univ (K*R (i+2)))
      ((mul_lt_mul_of_pos_left hRy hK).ne) hA hB hAB
    simp only [smul_eq_mul, hey, ← mul_left_comm K A, ← mul_left_comm K B, ← mul_add, hRc] at hbelow
    have hX := hconc.2 (show t i ∈ Ici T from hi) (show t (i+2) ∈ Ici T from hi.trans ht.le)
      hA.le hB.le hAB
    simp only [smul_eq_mul, htc] at hX
    obtain ⟨s,hs,hS⟩ := hcontact
    have hL := mul_le_mul_of_nonneg_left (hS i) hA.le
    have hR := mul_le_mul_of_nonneg_left (hS (i+2)) hB.le
    change A*f (t i)+B*f (t (i+2)) ≤ f (t (i+1)) at hX
    have h := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hX) hs
    change A * caY k a i ≤ A * (caY k a (i+1) + (f (t i)-f (t (i+1)))*s) at hL
    change B * caY k a (i+2) ≤ B * (caY k a (i+1) + (f (t (i+2))-f (t (i+1)))*s) at hR
    nlinarith only [hbelow,hL,hR,h,congrArg (fun c => c*caY k a (i+1)) hAB,
      congrArg (fun c => c*f (t (i+1))*s) hAB]
  · exact unique_at_strict_threshold_increase hz hlt

theorem eventually_contact_unique {a : ℕ → ℕ} {z : ℕ → ℝ} {k : ℕ} {f : ℝ → ℝ} {T : ℝ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z) (hk : 0 < k)
    (hconc : ConcaveOn ℝ (Ici T) f) :
    ∀ᶠ i in atTop, contact (abscissa f a) (caY k a) i → ∃ ε, UniqueCAMax ε (a i) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((time_top ha).eventually_ge_atTop T)
  filter_upwards [eventually_ge_atTop (N+1)] with i hi h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.1.ne'
  exact contact_unique_of_concave_triple ha hz hk hconc (hN j (by omega)) h.2

/-- A strictly concave upper bound on the log ordinate cannot be attained
at an interior state of a tied level. -/
theorem unique_of_strictConcave_log_bound {a : ℕ → ℕ} {z : ℕ → ℝ} {i : ℕ} {g : ℝ → ℝ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hg : StrictConcaveOn ℝ (Ici start) g)
    (hbound : ∀ j, Real.log (rho (a j)) ≤ g (time a j))
    (heq : Real.log (rho (a (i+1))) = g (time a (i+1))) :
    ∃ ε, UniqueCAMax ε (a (i+1)) := by
  rcases (hz.1 (Nat.le_succ i)).eq_or_lt with he | hlt
  · exfalso
    let t := time a
    let R (j : ℕ) := Real.log (rho (a j))
    let e := firstCritical (z i)
    have ht₁ := time_strict ha (Nat.lt_succ_self i)
    have ht₂ := time_strict ha (Nat.lt_succ_self (i+1))
    have ht := ht₁.trans ht₂
    have hr₁ : R (i+1) - R i = e * (t (i+1) - t i) := ca_threshold_log_increment hz i
    have hr₂ : R (i+2) - R (i+1) = e * (t (i+2) - t (i+1)) := by
      have h := ca_threshold_log_increment hz (i+1)
      rw [← he] at h
      exact h
    let B := (t (i+1) - t i)/(t (i+2) - t i)
    let A := 1-B
    have hB : 0 < B := div_pos (sub_pos.mpr ht₁) (sub_pos.mpr ht)
    have hA : 0 < A := sub_pos.mpr ((div_lt_one (sub_pos.mpr ht)).mpr
      (sub_lt_sub_right ht₂ _))
    have hAB : A+B = 1 := sub_add_cancel 1 B
    have hb : B*(t (i+2)-t i) = t (i+1)-t i := div_mul_cancel₀ _ (sub_pos.mpr ht).ne'
    have htc : A*t i+B*t (i+2) = t (i+1) := by dsimp only [A]; linarith only [hb]
    have hRc : A*R i+B*R (i+2) = R (i+1) := by
      have h₂ : R (i+2) = R i + e * (t (i+2) - t i) := by linarith only [hr₁,hr₂]
      calc
        _ = R i+e*(A*t i+B*t (i+2)-t i) := by rw [h₂]; dsimp only [A]; ring
        _ = _ := by rw [htc]; linarith only [hr₁]
    have hJ := hg.2 (time_ge ha i) (time_ge ha (i+2)) ht.ne hA hB hAB
    simp only [smul_eq_mul, ← show t = time a from rfl, htc] at hJ
    have hL := mul_le_mul_of_nonneg_left (hbound i) hA.le
    have hU := mul_le_mul_of_nonneg_left (hbound (i+2)) hB.le
    exact (not_lt_of_ge (show g (t (i+1)) ≤ A*g (t i)+B*g (t (i+2)) from
      calc
        _ = R (i+1) := heq.symm
        _ = A*R i+B*R (i+2) := hRc.symm
        _ ≤ _ := add_le_add hL hU)) hJ
  · exact unique_at_strict_threshold_increase hz hlt

theorem ConcaveOn_ca_tail_of_curvature_pos {f : ℝ → ℝ} {κ : ℝ}
    (hf : Regular f) (hκ : 0 < κ) (hc : Tendsto (curvature f) atTop (𝓝 κ)) :
    ∃ T : ℝ, ConcaveOn ℝ (Ici T) f := by
  obtain ⟨U,hU⟩ := eventually_atTop.mp (hc.eventually (Ioi_mem_nhds hκ))
  let T := max U (start+1)
  have hT : start < T := (by linarith : start < start+1).trans_le (le_max_right ..)
  have hD : ContDiffOn ℝ 1 (deriv f) (Ioi start) :=
    (hf.smooth.mono Ioi_subset_Ici_self).deriv_of_isOpen isOpen_Ioi (by norm_num)
  refine ⟨T, concaveOn_of_deriv2_nonpos (convex_Ici _) ?_ ?_ ?_ ?_⟩
  · exact hf.smooth.continuousOn.mono (fun _ hx => hT.le.trans hx)
  · rw [interior_Ici]
    exact fun _ ht => (hf.D (hT.trans ht)).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    exact (hD.differentiableOn (by norm_num)).mono (fun _ hx => hT.trans hx)
  · rw [interior_Ici]
    intro t ht
    have hpos : 0 < curvature f t := hU t ((le_max_left ..).trans ht.le)
    have hd := hf.pos t (hT.trans ht)
    have ht0 := start_pos.trans (hT.trans ht)
    change deriv (deriv f) t ≤ 0
    unfold curvature at hpos
    have h := (lt_div_iff₀ hd).mp hpos
    by_contra! hh
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht0.le) hh.le)) (by simpa using h)

end
end PaperIII
