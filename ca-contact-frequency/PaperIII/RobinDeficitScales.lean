import PaperIII.RobinQuantitative
import PaperIII.XARecords
import CAFrequency.CAReversal
import Mathlib.Algebra.Ring.GeomSum

/-! The CA mesh and the transfer of the order-one Ramanujan deficit
to every fixed order. -/
open CAFrequency FixedLevelFaithful Filter Set
open scoped BigOperators Topology
namespace PaperIII
noncomputable section

def robinLogTime (a : ℕ → ℕ) (i : ℕ) : ℝ := Real.log (time a i)

theorem robinLogTime_pos {a : ℕ → ℕ} (ha : CATailEnumeration a) (i : ℕ) :
    0 < robinLogTime a i := zero_lt_one.trans (log_gt_one_on_tail (time_ge ha i))

theorem robinLogTime_strictMono {a : ℕ → ℕ} (ha : CATailEnumeration a) :
    StrictMono (robinLogTime a) := by
  intro i j hij
  exact Real.log_lt_log (start_pos.trans_le (time_ge ha i)) (time_strict ha hij)

theorem robinLogTime_tendsto_atTop {a : ℕ → ℕ} (ha : CATailEnumeration a) :
    Tendsto (robinLogTime a) atTop atTop := Real.tendsto_log_atTop.comp (time_top ha)

theorem robinLogTime_step_tendsto_zero {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) :
    Tendsto (fun i => robinLogTime a (i+1)-robinLogTime a i) atTop (𝓝 0) := by
  have H := (tendsto_log_ca_state_div_threshold ha hz.2.1 hsc).inv₀ one_ne_zero
  have hL : Tendsto (fun x : ℝ => Real.log x/x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have HT := (hL.comp (tendsto_threshold_atTop hz hsc)).mul H
  have HT' : Tendsto (fun i => Real.log (z i)/time a i) atTop (𝓝 0) := by
    rw [inv_one,mul_one] at HT
    refine HT.congr fun i => ?_
    change Real.log (z i)/z i*(time a i/z i)⁻¹ = _
    field_simp [(zero_lt_one.trans (hz.2.1 i)).ne',(start_pos.trans_le (time_ge ha i)).ne']
  refine tendsto_const_nhds.squeeze HT' (fun i => ?_) (fun i => ?_)
  · exact sub_nonneg.mpr ((robinLogTime_strictMono ha).monotone (Nat.le_succ i))
  · have hp := start_pos.trans_le (time_ge ha i)
    have hq := start_pos.trans_le (time_ge ha (i+1))
    have h := Real.log_le_sub_one_of_pos (div_pos hq hp)
    rw [Real.log_div hq.ne' hp.ne'] at h
    refine h.trans ?_
    rw [← div_self hp.ne',← sub_div]
    exact div_le_div_of_nonneg_right (ca_log_width_le_log_threshold ha hz i) hp.le

/-- A monotone unbounded real sequence with a vanishing mesh can sample
any late target, including targets that depend on the face. -/
theorem exists_mesh_sampling {U : ℕ → ℝ} (hU : StrictMono U) (htop : Tendsto U atTop atTop)
    (hstep : Tendsto (fun i => U (i+1)-U i) atTop (𝓝 0)) :
    ∃ j : ℝ → ℕ, Tendsto j atTop atTop ∧ Tendsto (fun x => U (j x)-x) atTop (𝓝 0) := by
  classical
  have hex (x : ℝ) : ∃ n, x ≤ U n := (htop.eventually_ge_atTop x).exists
  let j (x : ℝ) := Nat.find (hex x)
  have hlo (x : ℝ) : x ≤ U (j x) := Nat.find_spec (hex x)
  have hj : Tendsto j atTop atTop := by
    refine tendsto_atTop.mpr fun n => ?_
    filter_upwards [eventually_gt_atTop (U n)] with x hx
    by_contra! h
    exact hx.not_ge ((hlo x).trans (hU.monotone h.le))
  refine ⟨j,hj,Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hstep.eventually (Iio_mem_nhds hε))
  filter_upwards [hj.eventually_ge_atTop (N+1)] with x hx
  have hpred : N ≤ j x-1 := by omega
  have hjp : j x-1+1 = j x := by omega
  have hleft : U (j x-1) < x :=
    lt_of_not_ge (Nat.find_min (hex x) (show j x-1 < j x by omega))
  have hs := hN _ hpred
  rw [hjp] at hs
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (sub_nonneg.mpr (hlo x))]
  linarith only [hs,hleft]

theorem ca_robin_mesh_sampling {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) :
    ∃ j : ℝ → ℕ, Tendsto j atTop atTop ∧
      Tendsto (fun x => robinLogTime a (j x)-x) atTop (𝓝 0) :=
  exists_mesh_sampling (robinLogTime_strictMono ha) (robinLogTime_tendsto_atTop ha)
    (robinLogTime_step_tendsto_zero ha hz hsc)

/-- The normalized fixed-order deficit has the same two leading constants
as the order-one deficit. The coefficient below tends to one. -/
def ramanujanOrderCoefficient (a : ℕ → ℕ) (γ : ℝ) (k i : ℕ) : ℝ :=
  (∑ j ∈ Finset.range k, (robinRatio (a i)/Real.exp γ)^j)/(k : ℝ)

theorem ramanujanOrderCoefficient_tendsto_one {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ} {k : ℕ}
    (ha : CATailEnumeration a) (hsc : CAThresholdScales a z γ) (hk : 0 < k) :
    Tendsto (ramanujanOrderCoefficient a γ k) atTop (𝓝 1) := by
  have H := (ca_robin_ratio_tendsto ha hsc).div_const (Real.exp γ)
  rw [div_self (Real.exp_ne_zero _)] at H
  have HE := tendsto_finsetSum (Finset.range k) (fun j _ => H.pow j)
  simp only [one_pow,Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one] at HE
  have HD := HE.div_const (k : ℝ)
  rw [div_self (Nat.cast_pos.mpr hk).ne'] at HD
  exact HD

theorem robinDeficit_eq_order_one_mul {a : ℕ → ℕ} (ha : CATailEnumeration a) (γ : ℝ)
    {k : ℕ} (hk : 0 < k) (i : ℕ) :
    robinDeficit k γ a i =
      (Real.exp γ*robinLogTime a i-rho (a i))*
        ((k : ℝ)*(Real.exp γ)^(k-1)*(robinLogTime a i)^(k-1))*
        ramanujanOrderCoefficient a γ k i := by
  let T := robinLogTime a i
  let E := Real.exp γ
  let A := E*T
  let R := rho (a i)
  have hA : 0 < A := mul_pos (Real.exp_pos _) (robinLogTime_pos ha i)
  have hK : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hR : robinRatio (a i)/E = R/A := by
    change R/T/E = R/(E*T)
    rw [div_div,mul_comm T E]
  have hgeom (j : ℕ) (hj : j ∈ Finset.range k) :
      A^(k-1)*(R/A)^j = A^(k-1-j)*R^j := by
    have H : k-1-j+j = k-1 := by have := Finset.mem_range.mp hj; omega
    calc
      _ = (A^(k-1-j)*A^j)*(R^j/A^j) := by rw [← pow_add,H,div_pow]
      _ = _ := by field_simp [(pow_pos hA j).ne']
  have hh : A^(k-1)*(∑ j ∈ Finset.range k, (R/A)^j) = ∑ j ∈ Finset.range k, A^(k-1-j)*R^j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl hgeom
  unfold ramanujanOrderCoefficient
  rw [hR]
  change E^k*T^k-R^k = (A-R)*((k : ℝ)*E^(k-1)*T^(k-1))*
    ((∑ j ∈ Finset.range k, (R/A)^j)/(k : ℝ))
  rw [show E^k*T^k = A^k from (mul_pow E T k).symm,
    show (k : ℝ)*E^(k-1)*T^(k-1) = (k : ℝ)*A^(k-1) by rw [mul_pow]; ring]
  have he : (A-R)*((k : ℝ)*A^(k-1))*((∑ j ∈ Finset.range k,(R/A)^j)/(k : ℝ)) =
      (A-R)*(A^(k-1)*(∑ j ∈ Finset.range k,(R/A)^j)) := by field_simp [hK.ne']
  rw [he,hh]
  have H := geom_sum₂_mul R A k
  simp_rw [mul_comm (R ^ _)] at H
  linear_combination H

end
end PaperIII
