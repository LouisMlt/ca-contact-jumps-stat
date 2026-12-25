import PaperIII.RobinHull
import PaperIII.FamilyFaces

/-! Strict Robin quotient records on the complete CA tail, Paper III §8. -/
open Filter Set CAFrequency FixedLevelFaithful
open scoped Topology
namespace PaperIII
noncomputable section

def robinRatio (n : ℕ) : ℝ := rho n / Real.log (Real.log (n : ℝ))

def IsXA (n : ℕ) : Prop :=
  10080 ≤ n ∧ ∀ m : ℕ, 10080 ≤ m → m < n → robinRatio m < robinRatio n

private theorem robin_den_pos {n : ℕ} (hn : 10080 ≤ n) : 0 < Real.log (Real.log (n : ℝ)) := by
  have h : Real.exp 3 < (10080 : ℝ) := by
    rw [show (3 : ℝ) = 1+1+1 by norm_num,Real.exp_add,Real.exp_add]
    have H : Real.exp 1 * Real.exp 1 * Real.exp 1 ≤ 3*3*3 := by
      gcongr <;> exact Real.exp_one_lt_three.le
    linarith
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ht := (Real.lt_log_iff_exp_lt hn').mpr (h.trans_le (by exact_mod_cast hn))
  exact Real.log_pos (by linarith)

theorem robinRatio_pos {n : ℕ} (hn : 10080 ≤ n) : 0 < robinRatio n :=
  div_pos (rho_pos (by omega)) (robin_den_pos hn)

theorem xa_reference : IsXA 10080 := ⟨le_rfl,fun _ h₁ h₂ => (h₂.not_ge h₁).elim⟩

/-- The strict extremal principle between consecutive CA states, including
consecutive states on a tied parameter level. -/
theorem robinRatio_lt_max_between_ca {a : ℕ → ℕ} {z : ℕ → ℝ} {j n : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (h₁ : a j < n) (h₂ : n < a (j+1)) :
    robinRatio n < max (robinRatio (a j)) (robinRatio (a (j+1))) := by
  have ha₀ : 0 < a j := (hz.2.2 j).1.1
  have hn₀ : 0 < n := ha₀.trans h₁
  have hmin (i : ℕ) : 10080 ≤ a i := (by decide : 10080 ≤ 55440).trans (tail_state_allowed ha i).2
  have hnmin := (hmin j).trans h₁.le
  let t := time a j
  let u := time a (j+1)
  let v := Real.log (n : ℝ)
  have htv : t < v := Real.log_lt_log (by exact_mod_cast ha₀) (by exact_mod_cast h₁)
  have hvu : v < u := Real.log_lt_log (by exact_mod_cast hn₀) (by exact_mod_cast h₂)
  let B := (v-t)/(u-t)
  let A := 1-B
  have hB : 0 < B := div_pos (sub_pos.mpr htv) (sub_pos.mpr (htv.trans hvu))
  have hA : 0 < A := sub_pos.mpr ((div_lt_one (sub_pos.mpr (htv.trans hvu))).mpr
    (sub_lt_sub_right hvu _))
  have hAB : A+B = 1 := sub_add_cancel 1 B
  have hBm : B*(u-t) = v-t := div_mul_cancel₀ _ (sub_pos.mpr (htv.trans hvu)).ne'
  have hv : A*t+B*u = v := by dsimp only [A]; linarith only [hBm]
  have hR := ca_threshold_log_increment hz j
  change Real.log (rho (a (j+1))) - Real.log (rho (a j)) = firstCritical (z j)*(u-t) at hR
  have hN := global_log_optimality (hz.2.2 j).1 hn₀
  change Real.log (rho n)-firstCritical (z j)*v ≤
    Real.log (rho (a j))-firstCritical (z j)*t at hN
  have hR' : Real.log (rho n) ≤ A*Real.log (rho (a j))+B*Real.log (rho (a (j+1))) := by
    have h := congrArg (fun x => firstCritical (z j)*x) hBm
    dsimp only [A]
    nlinarith only [hN,h,congrArg (fun x => B*x) hR]
  have hJ := strictConcave_log_log.2 (time_ge ha j) (time_ge ha (j+1))
    (htv.trans hvu).ne hA hB hAB
  change A*Real.log (Real.log t)+B*Real.log (Real.log u) <
    Real.log (Real.log (A*t+B*u)) at hJ
  rw [hv] at hJ
  have hlog (m : ℕ) (hm : 10080 ≤ m) : Real.log (robinRatio m) =
      Real.log (rho m)-Real.log (Real.log (Real.log (m : ℝ))) :=
    Real.log_div (rho_pos (by omega)).ne' (robin_den_pos hm).ne'
  have hstrict : Real.log (robinRatio n) <
      A*Real.log (robinRatio (a j))+B*Real.log (robinRatio (a (j+1))) := by
    rw [hlog n hnmin,hlog _ (hmin j),hlog _ (hmin (j+1))]
    change Real.log (rho n)-Real.log (Real.log v) <
      A*(Real.log (rho (a j))-Real.log (Real.log t))+
        B*(Real.log (rho (a (j+1)))-Real.log (Real.log u))
    linarith only [hR',hJ,show A*(Real.log (rho (a j))-Real.log (Real.log t))+
      B*(Real.log (rho (a (j+1)))-Real.log (Real.log u)) =
      A*Real.log (rho (a j))+B*Real.log (rho (a (j+1)))-
        (A*Real.log (Real.log t)+B*Real.log (Real.log u)) by ring]
  by_contra! h
  have hL := Real.log_le_log (robinRatio_pos (hmin j)) ((le_max_left ..).trans h)
  have hU := Real.log_le_log (robinRatio_pos (hmin (j+1))) ((le_max_right ..).trans h)
  linarith only [hstrict,mul_le_mul_of_nonneg_left hL hA.le,mul_le_mul_of_nonneg_left hU hB.le,
    congrArg (fun x => x*Real.log (robinRatio n)) hAB]

def StrictCATailRecord (a : ℕ → ℕ) (i : ℕ) : Prop :=
  ∀ j < i, robinRatio (a j) < robinRatio (a i)

/-- The two conditions are the finite initial comparison and the strict
record on the complete classical CA tail. -/
theorem xa_iff_ca_tail_record {a : ℕ → ℕ} {z : ℕ → ℝ} {i : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z) (_hi : 0 < i) :
    IsXA (a i) ↔ (∀ n : ℕ, 10080 ≤ n → n < 55440 → robinRatio n < robinRatio (a i)) ∧
      StrictCATailRecord a i := by
  have hmin (j : ℕ) : 10080 ≤ a j := (by decide : 10080 ≤ 55440).trans (tail_state_allowed ha j).2
  constructor
  · intro h
    exact ⟨fun n hn hn' => h.2 n hn (hn'.trans_le (tail_state_allowed ha i).2),
      fun j hj => h.2 (a j) (hmin j) (ha.strictMono hj)⟩
  · rintro ⟨hinitial,hrecord⟩
    refine ⟨hmin i,fun n hn hn' => ?_⟩
    by_cases h : n < 55440
    · exact hinitial n hn h
    have hn0 : a 0 ≤ n := by rw [ha.reference]; omega
    have hex : ∃ j, n < a j := ⟨i,hn'⟩
    let j := Nat.find hex
    have hj : n < a j := Nat.find_spec hex
    have hji : j ≤ i := Nat.find_min' hex hn'
    have hj0 : 0 < j := by by_contra! h; exact hj.not_ge (show a j ≤ n by rwa [show j=0 by omega])
    let l := j-1
    have hlj : l+1 = j := by dsimp [l]; omega
    have hl : a l ≤ n := le_of_not_gt (Nat.find_min hex (show l < j by omega))
    rcases hl.eq_or_lt with he | hl
    · rw [← he]
      exact hrecord l (by omega)
    · have hlt := robinRatio_lt_max_between_ca ha hz hl (show n < a (l+1) by rwa [hlj])
      apply hlt.trans_le
      rw [hlj]
      exact max_le (hrecord l (by omega)).le
        (hji.eq_or_lt.elim (fun h => h ▸ le_rfl) (fun h => (hrecord j h).le))

theorem ca_record_of_positive_intercept_parameter {a : ℕ → ℕ} {k i : ℕ} {A B : ℝ}
    (ha : CATailEnumeration a) (hk : 0 < k) (hB : 0 < B)
    (hle : ∀ j, caY k a j ≤ A*abscissa (robinPower k) a j-B)
    (he : caY k a i = A*abscissa (robinPower k) a i-B) : StrictCATailRecord a i := by
  let x := abscissa (robinPower k) a
  let y := caY k a
  have hx (j : ℕ) : 0 < x j := pow_pos (zero_lt_one.trans (log_gt_one_on_tail (time_ge ha j))) _
  have hratio (j : ℕ) : robinRatio (a j)^k = y j/x j := by
    unfold robinRatio x y caY Y abscissa robinPower time
    rw [div_pow]
  intro j hj
  have hgap := abscissa_strict ha (robinPower_regular hk) hj
  have hstrict := div_lt_div_of_pos_left hB (hx j) hgap
  have hL := div_le_div_of_nonneg_right (hle j) (hx j).le
  change y j/x j ≤ (A*x j-B)/x j at hL
  have hU : y i/x i = A-B/x i := by
    change y i = A*x i-B at he
    rw [he,sub_div,mul_div_cancel_right₀ _ (hx i).ne']
  rw [sub_div,mul_div_cancel_right₀ _ (hx j).ne'] at hL
  have H : robinRatio (a j)^k < robinRatio (a i)^k := by
    rw [hratio,hratio,hU]
    linarith only [hstrict,hL]
  by_contra! h
  have hmin : 10080 ≤ a i := (by decide : 10080 ≤ 55440).trans (tail_state_allowed ha i).2
  exact H.not_ge (pow_le_pow_left₀ (robinRatio_pos hmin).le h k)

/-- A zero-intercept support makes the point a global CA-tail maximizer.
It is a strict tail record exactly when it is the first such maximizer. -/
theorem ca_record_iff_earliest_of_zero_intercept {a : ℕ → ℕ} {k i : ℕ} {A : ℝ}
    (ha : CATailEnumeration a) (hk : 0 < k)
    (hle : ∀ j, caY k a j ≤ A*abscissa (robinPower k) a j)
    (he : caY k a i = A*abscissa (robinPower k) a i) :
    (∀ j, robinRatio (a j) ≤ robinRatio (a i)) ∧
      (StrictCATailRecord a i ↔ ∀ j, robinRatio (a j) = robinRatio (a i) → i ≤ j) := by
  let x := abscissa (robinPower k) a
  let y := caY k a
  have hx (j : ℕ) : 0 < x j := pow_pos (zero_lt_one.trans (log_gt_one_on_tail (time_ge ha j))) _
  have hp (j : ℕ) : 0 < robinRatio (a j) :=
    robinRatio_pos ((by decide : 10080 ≤ 55440).trans (tail_state_allowed ha j).2)
  have hratio (j : ℕ) : robinRatio (a j)^k = y j/x j := by
    unfold robinRatio x y caY Y abscissa robinPower time
    rw [div_pow]
  have hmax (j : ℕ) : robinRatio (a j) ≤ robinRatio (a i) := by
    have H := (div_le_iff₀ (hx j)).mpr (hle j)
    have HI := (div_eq_iff (hx i).ne').mpr he
    by_contra! h
    have hh := pow_lt_pow_left₀ h (hp i).le hk.ne'
    rw [hratio,hratio,HI] at hh
    exact hh.not_ge H
  refine ⟨hmax,?_⟩
  constructor
  · intro h j hj
    exact le_of_not_gt (fun hji => (h j hji).ne hj)
  · intro h j hj
    exact (hmax j).lt_of_ne (fun he' => hj.not_ge (h j he'))

theorem ca_robin_ratio_tendsto {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ}
    (ha : CATailEnumeration a) (hsc : CAThresholdScales a z γ) :
    Tendsto (fun i => robinRatio (a i)) atTop (𝓝 (Real.exp γ)) := by
  let L := caIndexLog
  have hL : Tendsto L atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_mono
      (fun i : ℕ => show (i : ℝ) ≤ (i : ℝ)+2 by linarith) tendsto_natCast_atTop_atTop)
  have hLp (i : ℕ) : 0 < L i := Real.log_pos (by
    linarith only [Nat.cast_nonneg (α := ℝ) i])
  have hlog : Tendsto (fun i => Real.log (L i)/L i) atTop (𝓝 0) := by
    have H : Tendsto (fun x : ℝ => Real.log x/x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    exact H.comp hL
  have hu : Tendsto (fun i => Real.log (time a i)/L i) atTop (𝓝 1) := by
    have H := ((hsc.abscissa.div_atTop hL).add hlog).const_add 1
    simp only [add_zero] at H
    refine H.congr (fun i => ?_)
    change 1 + ((Real.log (time a i)-(L i+Real.log (L i)))/L i+Real.log (L i)/L i) = _
    field_simp [(hLp i).ne']
    ring
  have hρ : Tendsto (fun i => rho (a i)/L i) atTop (𝓝 (Real.exp γ)) := by
    refine (Real.continuous_exp.continuousAt.tendsto.comp hsc.ordinate).congr (fun i => ?_)
    have h := rho_pos ((tail_state_allowed ha i).1.choose_spec.1)
    rw [Function.comp_apply, ← Real.log_div h.ne' (hLp i).ne', Real.exp_log (div_pos h (hLp i))]
  have H := hρ.div hu one_ne_zero
  rw [div_one] at H
  refine H.congr (fun i => ?_)
  exact div_div_div_cancel_right₀ (hLp i).ne' _ _

theorem eventually_max_preserving_XA {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ} {k : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z) (hsc : CAThresholdScales a z γ)
    (hk : 0 < k) (hRobin : StrictRobinOnTail a γ) (hdeficit : CARobinDeficitLimit a γ k)
    (hinitial : ∀ n : ℕ, 10080 ≤ n → n < 55440 → robinRatio n < Real.exp γ) :
    ∀ᶠ i in atTop, maxPreservingContact (abscissa (robinPower k) a) (caY k a) i → IsXA (a i) := by
  obtain ⟨n,hn,hmax⟩ := Finset.exists_max_image (Finset.Ico 10080 55440) robinRatio
    ⟨10080,Finset.mem_Ico.mpr ⟨le_rfl,by decide⟩⟩
  have hE := hinitial n (Finset.mem_Ico.mp hn).1 (Finset.mem_Ico.mp hn).2
  filter_upwards [(ca_robin_ratio_tendsto ha hsc).eventually (Ioi_mem_nhds hE)] with i hi hp
  obtain ⟨hpos,s,hs⟩ := maxPreservingContact_contact hp
  have hB := (ca_robin_support_positive_intercept_parameter ha hk hRobin hdeficit hs).2
  refine (xa_iff_ca_tail_record ha hz hpos).mpr ⟨fun m hm hm' =>
    (hmax m (Finset.mem_Ico.mpr ⟨hm,hm'⟩)).trans_lt hi, ?_⟩
  apply ca_record_of_positive_intercept_parameter (A := s) ha hk hB _ (by ring)
  intro j
  exact (hs.2 j).trans_eq (by ring)

theorem ca_max_preserving_XA_limits {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ} {k B : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hB : ClassicalCAMaxMultiplicityBound B) (hsc : CAThresholdScales a z γ)
    (hpnt : PrimeRankAsymptotic) (hk : 0 < k) (hsieve : SelbergTupleUpperBound)
    (hmajor : TupleSingularSeriesMajorant) (hmean : TotientRatioPowerMean)
    (hRobin : StrictRobinOnTail a γ) (hdeficit : CARobinDeficitLimit a γ k)
    (hinitial : ∀ n : ℕ, 10080 ≤ n → n < 55440 → robinRatio n < Real.exp γ) :
    let q := fun i => maxPreservingContact (abscissa (robinPower k) a) (caY k a) i ∧ IsXA (a i)
    Tendsto (prefixMean (CAFrequency.indicator q)) atTop (𝓝 0) ∧ LateCompletedFaceLimits a q := by
  intro q
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (eventually_max_preserving_XA ha hz hsc hk hRobin hdeficit hinitial)
  have hcofinal (M : ℕ) : ∃ i > M, q i := by
    obtain ⟨i,hi,hp⟩ := ca_max_preserving_cofinal ha hk hRobin hdeficit (max M N)
    exact ⟨i,(le_max_left ..).trans_lt hi,hp,hN i ((le_max_right ..).trans hi.le) hp⟩
  have hf := robinPower_regular hk
  have hc := tendsto_curvature_robinPower hk
  have hd := ca_critical_density_zero ha hz hB hsc hpnt hk hf hc hsieve hmajor hmean
  have hsub (i : ℕ) (hi : q i) : contact (abscissa (robinPower k) a) (caY k a) i :=
    maxPreservingContact_contact hi.1
  exact ⟨density_zero_of_subset hsub hd,
    completed_faces_of_cofinal_contacts ha hz hB hsc hk hf zero_lt_one hc hsub hcofinal hd⟩

end
end PaperIII
