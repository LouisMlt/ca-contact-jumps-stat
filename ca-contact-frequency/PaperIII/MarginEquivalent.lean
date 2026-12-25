import PaperIII.QuantitativeFaces
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-! The relative-error version of fitted-slope conservation used in
the arithmetic margin equivalent. -/
open CAFrequency Filter Asymptotics
open scoped BigOperators Topology
namespace PaperIII
noncomputable section

theorem sum_range_equivalent_of_equivalent {f g : ℕ → ℝ}
    (h : f ~[atTop] g) (hg : 0 ≤ g)
    (htop : Tendsto (fun n => ∑ i ∈ Finset.range n, g i) atTop atTop) :
    (fun n => ∑ i ∈ Finset.range n, f i) ~[atTop] fun n => ∑ i ∈ Finset.range n, g i := by
  apply IsLittleO.isEquivalent
  refine (h.isLittleO.sum_range hg htop).congr (fun n => ?_) (fun _ => rfl)
  simp only [Pi.sub_apply,Finset.sum_sub_distrib]

/-- Relative errors in fitted log slopes can be substituted in the exact
conservation identity when the target scale has a divergent cumulative mass. -/
theorem sum_margin_equivalent_of_sampled_profile {x y : ℕ → ℝ} (hx : StrictMono x) (hy : StrictMono y)
    {c : ℕ → ℕ} (hc : StrictMono c) (h0 : c 0 = 0)
    (hface : ∀ j, AdjacentContacts x y (c j) (c (j+1))) {g w : ℕ → ℝ}
    (hw : ∀ i, 0 < w i)
    (hg : (fun i : ℕ => ((i : ℝ)+2)*(g i-g (i+1))) ~[atTop] w)
    (hs : (fun N => ∑ i ∈ Finset.range N, w i) ~[atTop] fun N => (N : ℝ)*w N)
    (htop : Tendsto (fun N : ℕ => (N : ℝ)*w N) atTop atTop)
    (he : (fun i => Real.log (fittedSlope x y c hc h0 i)-g i) =o[atTop] w) :
    (fun N => ∑ i ∈ Finset.range (N+1), margin x y i) ~[atTop] fun N => (N : ℝ)*w N := by
  let e (i : ℕ) := Real.log (fittedSlope x y c hc h0 i)-g i
  let A (N : ℕ) := (N : ℝ)*w N
  have he' : e =o[atTop] w := he
  have hsum : Tendsto (fun N => ∑ i ∈ Finset.range N, w i) atTop atTop := hs.symm.tendsto_atTop htop
  have hse : (fun N => ∑ i ∈ Finset.range N, e i) =o[atTop] A :=
    (he'.sum_range (fun i => (hw i).le) hsum).trans_isBigO hs.isBigO
  have hconst : (fun _ : ℕ => e 0) =o[atTop] A :=
    (isLittleO_const_left.mpr (Or.inr (tendsto_norm_atTop_atTop.comp htop)))
  have hc' : (fun N : ℕ => ((N : ℝ)+1)*e N) =o[atTop] A := by
    refine (isLittleO_iff_tendsto' ((htop.eventually_gt_atTop 0).mono fun _ h h' => (h.ne' h').elim)).mpr ?_
    have HE := (isLittleO_iff_tendsto' (Eventually.of_forall (fun n h => ((hw n).ne' h).elim))).mp he'
    have HT := (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).const_add 1
    rw [add_zero] at HT
    have H := HT.mul HE
    simp only [mul_zero] at H
    refine H.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    change (1+(N : ℝ)⁻¹)*(e N/w N) = ((N : ℝ)+1)*e N/A N
    unfold A
    field_simp [(Nat.cast_pos.mpr hN).ne',(hw N).ne']
  have herror : (fun N => (∑ i ∈ Finset.range N, e i)+e 0-((N : ℝ)+1)*e N) =o[atTop] A :=
    (hse.add hconst).sub hc'
  have hmain := (sum_range_equivalent_of_equivalent hg (fun i => (hw i).le) hsum).trans hs
  have H := hmain.add_isLittleO herror
  apply H.congr_left
  refine Eventually.of_forall fun N => ?_
  change (∑ i ∈ Finset.range N, ((i : ℝ)+2)*(g i-g (i+1)))+
    ((∑ i ∈ Finset.range N, e i)+e 0-((N : ℝ)+1)*e N) =
      ∑ i ∈ Finset.range (N+1), margin x y i
  rw [sum_margin_eq_fitted_logSlope hx hy hc h0 hface,sum_weighted_successive_drops]
  unfold e
  rw [Finset.sum_sub_distrib]
  ring


/-- The arithmetic envelope error stays small relative to the envelope
decay after passing from elementary slopes to fitted slopes. -/
theorem fitted_envelope_relative_error {x y U : ℕ → ℝ} {L d E : ℝ → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) (hU : Monotone U) (hUtop : Tendsto U atTop atTop)
    {c : ℕ → ℕ} (hc : StrictMono c) (h0 : c 0 = 0)
    (hface : ∀ j, AdjacentContacts x y (c j) (c (j+1)))
    (hantiL : ∀ᶠ u : ℝ in atTop, ∀ v ≥ u, L v ≤ L u)
    (hantiE : AntitoneOn E (Set.Ici 4)) (hsmallE : Tendsto (fun u => u*E u) atTop (𝓝 0))
    (hdecay : ∃ a : ℝ, 0 < a ∧ ∃ T : ℝ, 7 ≤ T ∧ ∀ u ≥ T, a/u ≤ d u ∧
      ∀ v ∈ Set.Icc u (u+1), d u/2 ≤ d v)
    (hquant : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop,
      |Real.log (edgeSlope x y i)-L (U i)| ≤ C*E (U i))
    (hlocal : ∀ᶠ l in atTop, ∀ v, AdjacentContacts x y l v → U (v-1) ≤ U l+1) :
    (fun i => Real.log (fittedSlope x y c hc h0 i)-L (U i)) =o[atTop] fun i => d (U i) := by
  obtain ⟨C,hC,hq⟩ := hquant
  obtain ⟨a,ha,T,hT,hd⟩ := hdecay
  refine isLittleO_iff.mpr fun ε hε => ?_
  have HS := hsmallE.const_mul (6*C)
  rw [mul_zero] at HS
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (hq.and (hlocal.and (hUtop.eventually
    ((eventually_ge_atTop T).and (hantiL.and (HS.eventually (Iio_mem_nhds (mul_pos hε ha))))))))
  filter_upwards [eventually_ge_atTop (c J)] with i hi
  obtain ⟨j,hli,hir⟩ := index_in_contact_gap hc (show c 0 ≤ i by simp [h0])
  let l := c j
  let r := c (j+1)-1
  have hlr : l ≤ r := by have := (hface j).1; dsimp [l,r]; omega
  have hir' : i ≤ r := by dsimp [r]; omega
  have hlJ : J ≤ l := by
    have H : J ≤ j := by
      by_contra! h
      exact (not_lt_of_ge ((hc.monotone (Nat.succ_le_of_lt h)).trans hi)) hir
    exact H.trans hc.le_apply
  obtain ⟨hl,hloc,hT',hL,hS⟩ := hJ l hlJ
  have hr := (hJ r (hlJ.trans hlr)).1
  have hUl : 0 < U l := (by norm_num : (0 : ℝ) < 7).trans_le (hT.trans hT')
  have hUl4 : 4 ≤ U l := (by norm_num : (4 : ℝ) ≤ 7).trans (hT.trans hT')
  let B := C*E (U l)
  have heR : |Real.log (edgeSlope x y r)-L (U r)| ≤ B :=
    hr.trans (mul_le_mul_of_nonneg_left (hantiE hUl4 (hUl4.trans (hU hlr)) (hU hlr)) hC)
  have hm := adjacent_face_endpoint_reversal hx (hface j)
  let μ := secant x y (c j) (c (j+1))
  have hm₁ : Real.log (edgeSlope x y l) ≤ Real.log μ :=
    Real.log_le_log (secant_pos hx hy (Nat.lt_succ_self _)) hm.1
  have hm₂ : Real.log μ ≤ Real.log (edgeSlope x y r) :=
    Real.log_le_log (secant_pos hx hy (hface j).1) hm.2
  have hLi : L (U i) ≤ L (U l) := hL _ (hU hli)
  have hLr : L (U r) ≤ L (U i) := (hJ i (hlJ.trans hli)).2.2.2.1 _ (hU hir')
  have hfit : |Real.log μ-L (U i)| ≤ B := abs_le.mpr
    ⟨by linarith only [hm₁,(abs_le.mp hl).1,hLi],by linarith only [hm₂,(abs_le.mp heR).2,hLr]⟩
  have hdl := (hd (U l) hT').1
  have hdi := (hd (U l) hT').2 (U i) ⟨hU hli,(hU hir').trans (hloc _ (hface j))⟩
  have hdp : 0 < d (U i) := (half_pos ((div_pos ha hUl).trans_le hdl)).trans_le hdi
  have hB : B ≤ ε*d (U i) := by
    have hS' : (6*C)*(U l*E (U l)) < ε*a := hS
    have h := (lt_div_iff₀ hUl).mpr (show (6*B)*U l < ε*a by
      unfold B
      linarith only [hS',show 6*(C*E (U l))*U l=(6*C)*(U l*E (U l)) by ring])
    have h' := mul_le_mul_of_nonneg_left hdl hε.le
    have h'' := mul_le_mul_of_nonneg_left hdi hε.le
    have hp := mul_pos hε hdp
    linarith only [h,h',h'',hp,show ε*a/U l=ε*(a/U l) by ring,show ε*(d (U l)/2)=(ε*d (U l))/2 by ring]
  change ‖Real.log (fittedSlope x y c hc h0 i)-L (U i)‖ ≤ ε*‖d (U i)‖
  rw [fittedSlope_eq_secant hc h0 hli hir,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hdp]
  exact hfit.trans hB

end
end PaperIII
