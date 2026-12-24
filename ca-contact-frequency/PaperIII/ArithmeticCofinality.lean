import PaperIII.Families

open Filter CAFrequency FixedLevelFaithful
open scoped Topology
namespace PaperIII
noncomputable section

private theorem contacts_cofinal_of_growth {x y : ℕ → ℝ}
    (hx : ∀ i, 0 < x i) (hxTop : Tendsto x atTop atTop)
    (hy : Monotone y) (hyTop : Tendsto y atTop atTop)
    (hratio : Tendsto (fun i => y i / x i) atTop (𝓝 0)) :
    ∀ N, ∃ i > N, contact x y i := by
  classical
  intro N
  obtain ⟨j,hj⟩ := (hyTop.eventually_gt_atTop (y N)).exists
  let s := (y j - y N) / (2 * x j)
  have hs : 0 < s := div_pos (sub_pos.mpr hj) (by positivity [hx j])
  let score (i : ℕ) := y i - s * x i
  have hjscore : y N < score j := by
    dsimp [score, s]
    field_simp [(hx j).ne']
    nlinarith only [hj, hx j]
  have htail : ∀ᶠ i in atTop, score i < score j := by
    have h := hxTop.eventually_gt_atTop (-(score j) / (s/2))
    filter_upwards [hratio.eventually (Iio_mem_nhds (half_pos hs)), h] with i hi hi'
    have hb := (div_lt_iff₀ (half_pos hs)).mp hi'
    change y i / x i < s/2 at hi
    have ha := (div_lt_iff₀ (hx i)).mp hi
    dsimp [score]
    nlinarith only [ha,hb]
  obtain ⟨K,hK⟩ := eventually_atTop.mp htail
  let F := Finset.range (max K (j+1))
  have hjF : j ∈ F := Finset.mem_range.mpr ((Nat.lt_succ_self j).trans_le (le_max_right ..))
  obtain ⟨i,hi,himax⟩ := Finset.exists_max_image F score ⟨j,hjF⟩
  have hSi : y N < score i := hjscore.trans_le (himax j hjF)
  have hiN : N < i := by
    by_contra! h
    have := hy h
    dsimp [score] at hSi
    linarith only [hSi,this,mul_pos hs (hx i)]
  refine ⟨i,hiN,(Nat.zero_le N).trans_lt hiN,s,hs.le,fun m => ?_⟩
  have hm : score m ≤ score i := by
    by_cases h : m ∈ F
    · exact himax m h
    · have h' := Nat.le_of_not_gt (fun hm => h (Finset.mem_range.mpr hm))
      exact (hK m ((le_max_left K (j+1)).trans h')).le.trans (himax j hjF)
  dsimp [score] at hm
  linarith only [hm, show (x m - x i) * s = s*x m-s*x i by ring]

private theorem arithmetic_growth {a : ℕ → ℕ} {z : ℕ → ℝ} {γ b β : ℝ} {k : ℕ}
    (ha : CATailEnumeration a) (hsc : CAThresholdScales a z γ) (hk : 0 < k)
    (hb : 0 < b) (hβ : 0 < β) {v : ℕ → ℝ} (hv : Tendsto v atTop atTop)
    (hsmall : Tendsto (fun i => Real.log (Real.log (time a i)) / (v i)^β) atTop (𝓝 0)) :
    ∀ N, ∃ i > N, contact (fun j => expPower b β (v j)) (caY k a) i := by
  let R (i : ℕ) := Real.log (rho (a i))
  let u (i : ℕ) := Real.log (time a i)
  have hR : ∀ i, 0 < rho (a i) := fun i => rho_pos (by have := (tail_state_allowed ha i).2; omega)
  have hpow : Tendsto (fun i => (v i)^β) atTop atTop := (tendsto_rpow_atTop hβ).comp hv
  have hx : Tendsto (fun i => expPower b β (v i)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (hpow.const_mul_atTop hb)
  have hidx : Tendsto caIndexLog atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_mono
      (fun i : ℕ => show (i : ℝ) ≤ (i : ℝ) + 2 by linarith) tendsto_natCast_atTop_atTop)
  have hRtop : Tendsto R atTop atTop := by
    refine ((Real.tendsto_log_atTop.comp hidx).atTop_add hsc.ordinate).congr ?_
    intro i
    dsimp [R]
    ring
  have exp_ordinate (i : ℕ) : Real.exp ((k : ℝ) * R i) = caY k a i := by
    simp only [R, caY, Y, mul_comm (k : ℝ), ← Real.rpow_def_of_pos (hR i), Real.rpow_natCast]
  have hy : Tendsto (caY k a) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (hRtop.const_mul_atTop (Nat.cast_pos.mpr hk))).congr exp_ordinate
  have hupper : ∀ᶠ i in atTop, R i ≤ Real.log (u i) + (γ+1) := by
    filter_upwards [hidx.eventually_gt_atTop (Real.exp 1),
      hsc.abscissa.eventually (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)),
      hsc.ordinate.eventually (Iio_mem_nhds (by linarith : γ < γ+1))] with i hi ht ht'
    change -1 < u i - (caIndexLog i + Real.log (caIndexLog i)) at ht
    change R i - Real.log (caIndexLog i) < γ+1 at ht'
    have hlog := (Real.lt_log_iff_exp_lt (Real.exp_pos 1 |>.trans hi)).mpr hi
    have h := Real.log_le_log ((Real.exp_pos 1).trans hi) (show caIndexLog i ≤ u i by linarith)
    linarith
  have hsmall' := (hsmall.const_mul (k : ℝ)).add
    ((tendsto_inv_atTop_zero.comp hpow).const_mul ((k : ℝ)*(γ+1)))
  simp only [mul_zero, add_zero] at hsmall'
  have hbound : ∀ᶠ i in atTop, (k : ℝ) * R i - b * (v i)^β ≤ -(b/2) * (v i)^β := by
    filter_upwards [hupper, hsmall'.eventually (Iio_mem_nhds (half_pos hb)),
      hpow.eventually_gt_atTop 0] with i hR' hs hp
    change (k : ℝ)*(Real.log (u i)/(v i)^β) + (k : ℝ)*(γ+1)*((v i)^β)⁻¹ < b/2 at hs
    rw [← div_eq_mul_inv, ← mul_div_assoc, ← add_div, ← mul_add] at hs
    have H := (div_lt_iff₀ hp).mp hs
    have H' := mul_le_mul_of_nonneg_left hR' (Nat.cast_nonneg k : 0 ≤ (k : ℝ))
    linarith only [H,H']
  have hneg : Tendsto (fun i => (k : ℝ) * R i - b * (v i)^β) atTop atBot :=
    tendsto_atBot_mono' atTop hbound ((tendsto_const_mul_atBot_of_neg (by linarith : -(b/2) < 0)).mpr hpow)
  have hratio : Tendsto (fun i => caY k a i / expPower b β (v i)) atTop (𝓝 0) := by
    refine (Real.tendsto_exp_atBot.comp hneg).congr ?_
    intro i
    rw [Function.comp_apply, Real.exp_sub, exp_ordinate, expPower]
  exact contacts_cofinal_of_growth (fun _ => Real.exp_pos _) hx
    (caY_strictMono ha hk).monotone hy hratio

/-- Cofinality of both arithmetic families, using the classical CA scales. -/
theorem ca_arithmetic_families_cofinal {a : ℕ → ℕ} {z : ℕ → ℝ} {γ b β η : ℝ} {k : ℕ}
    (ha : CATailEnumeration a) (hsc : CAThresholdScales a z γ) (hk : 0 < k)
    (hb : 0 < b) (hβ : 0 < β) (_hβ1 : β < 1) (hη : 1 < η) :
    (∀ N, ∃ i > N, contact (abscissa (arithmeticPower b β) a) (caY k a) i) ∧
    (∀ N, ∃ i > N, contact (abscissa (arithmeticLogPower b η) a) (caY k a) i) := by
  let u (i : ℕ) := Real.log (time a i)
  have hu : Tendsto u atTop atTop := Real.tendsto_log_atTop.comp (time_top ha)
  constructor
  · apply arithmetic_growth ha hsc hk hb hβ hu
    exact ((Asymptotics.isLittleO_iff_tendsto' ((eventually_gt_atTop (0 : ℝ)).mono
      fun x hx h => ((Real.rpow_pos_of_pos hx β).ne' h).elim)).mp
      (isLittleO_log_rpow_atTop hβ)).comp hu
  · let v (i : ℕ) := Real.log (u i)
    have hv : Tendsto v atTop atTop := Real.tendsto_log_atTop.comp hu
    apply arithmetic_growth ha hsc hk hb (zero_lt_one.trans hη) hv
    refine ((tendsto_rpow_neg_atTop (sub_pos.mpr hη)).comp hv).congr' ?_
    filter_upwards [hv.eventually_gt_atTop 0] with i hi
    change (v i)^(-(η-1)) = v i / (v i)^η
    rw [neg_sub, Real.rpow_sub hi, Real.rpow_one]

end
end PaperIII
