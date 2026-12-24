import PaperIII.PrimeShiftWindow

open Filter Set CAFrequency
open scoped Topology BigOperators
namespace PaperIII
noncomputable section

def tuplePrimeRoots {r : ℕ} (X : ℕ) (d : Fin r → ℕ) : Finset ℕ :=
  (Finset.range (X+1)).filter (fun j => r+1 < j ∧ j.Prime ∧ ∀ k, (j+d k).Prime)

/-- Uniform upper-bound sieve of Lichtman–Teräväinen, Lemma 2.3
(Friedlander–Iwaniec, Theorem 7.16). The discarded roots are sufficient
to handle inadmissible tuples, since an obstructing prime is at most r+1. -/
def SelbergTupleUpperBound : Prop :=
  ∀ r : ℕ, 0 < r → ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ X : ℕ in atTop,
    ∀ d : Fin r → ℕ, orderedShifts d → (∀ j, d j ≤ X) →
      ((tuplePrimeRoots X d).card : ℝ) ≤
        A * ((X : ℝ) / Real.log (X : ℝ)^(r+1)) * tupleSingularSeries d

private def sieveBox (r H : ℕ) : Finset (Fin (r+1) → Fin (H+1)) :=
  orderedShiftBox (r+1) H

private def sieveSlab {r H : ℕ} (v : Fin (r+1) → ℝ) (c W : ℝ) : Finset (Fin (r+1) → Fin (H+1)) :=
  (sieveBox r H).filter (fun d => |(∑ j, shiftWeight v j * (d j).val) - c| ≤ W)

private def inPrimeSlab {r : ℕ} (K : ℝ) (v : Fin r → ℝ) (c η : ℝ) (j : ℕ) : Prop :=
  (∀ h, primeGapBlock r j h ≤ K) ∧ |(∑ h, v h * primeGapBlock r j h) - c| ≤ η

/-- Inject retained prime blocks into a finite union of sifted tuples.
The root is retained as a separate coordinate in the injection. -/
theorem primeSlab_count_le_tuple_sum {r H N X : ℕ} {K η c Y : ℝ}
    (v : Fin (r+1) → ℝ) (hK : 0 ≤ K) (hX : 2 ≤ X) (hXr : primeAt N ≤ X)
    (hY : (r+2 : ℕ) < Y) (hsmall : 2*((r+1 : ℕ):ℝ)*K*Real.log (X : ℝ) ≤ X)
    (hH : 2*((r+1 : ℕ):ℝ)*K*Real.log (X : ℝ) ≤ H) {τ : ℝ} (hτ : 0 ≤ τ)
    (hτv : (∑ i, |v i|) * K * τ ≤ η)
    (hlog : ∀ j < N, Y ≤ (primeAt j : ℝ) → (∀ i, primeGapBlock (r+1) j i ≤ K) →
      ∀ i : Fin (r+1), |Real.log (primeAt (j+i.val) : ℝ) / Real.log (X : ℝ) - 1| ≤ τ) :
    prefixCount (inPrimeSlab K v c η) N ≤ ⌈Y⌉₊ +
        ∑ d ∈ sieveSlab (H := H) v (c*Real.log (X : ℝ)) (2*η*Real.log (X : ℝ)),
          (tuplePrimeRoots X (fun j => (d j).val)).card := by
  classical
  let P := inPrimeSlab K v c η
  let F := @Finset.filter ℕ P (Classical.decPred P) (Finset.range N)
  have memF {i : ℕ} : i ∈ F ↔ i ∈ Finset.range N ∧ P i :=
    @Finset.mem_filter ℕ P (Classical.decPred P) (Finset.range N) i
  let good (i : ℕ) := Y ≤ (primeAt i : ℝ)
  let T := sieveSlab (H := H) v (c*Real.log (X : ℝ)) (2*η*Real.log (X : ℝ))
  have hcut : (F.filter (fun j => ¬ good j)).card ≤ ⌈Y⌉₊ := by
    rw [← Finset.card_range ⌈Y⌉₊]
    exact Finset.card_le_card_of_injOn primeAt (by
      intro i hi
      have hh := ((Finset.mem_filter (p := fun j => ¬ good j)).mp hi).2
      exact Finset.mem_range.mpr (Nat.lt_ceil.mpr (lt_of_not_ge hh))) primeAt_strict.injective.injOn
  let d (j : ℕ) (l : Fin (r+1)) : Fin (H+1) := ⟨min (primeShifts (r+1) j l) H, by
    have := min_le_right (primeShifts (r+1) j l) H
    omega⟩
  let g (j : ℕ) : Σ _ : (Fin (r+1) → Fin (H+1)), ℕ := ⟨d j, primeAt j⟩
  have hcard : (F.filter good).card ≤ (T.sigma (fun d => tuplePrimeRoots X (fun j => (d j).val))).card := by
    apply Finset.card_le_card_of_injOn g
    · intro j hj
      obtain ⟨hjF,hjY⟩ := (Finset.mem_filter (p := good)).mp hj
      obtain ⟨hjN,hjP⟩ := memF.mp hjF
      have hjLt := Finset.mem_range.mp hjN
      have hjX := (primeAt_strict.monotone hjLt.le).trans hXr
      obtain ⟨hjbox,hjslab⟩ := hjP
      have hd' (l : Fin (r+1)) : (d j l).val = primeShifts (r+1) j l := by
        have hwidth := primeGapBlock_shift_le hK hX hjX hjbox hsmall (l.val+1) l.isLt
        have hpN := primeAt_strict.monotone (show j ≤ j+(l.val+1) by omega)
        have hR : ((l.val+1 : ℕ) : ℝ) ≤ ((r+1 : ℕ) : ℝ) := by exact_mod_cast l.isLt
        have hcomp := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR (by norm_num : (0 : ℝ) ≤ 2)) hK)
          (Real.log_nonneg (x := (X : ℝ)) (by exact_mod_cast (show 1 ≤ X by omega)))
        have h : (primeShifts (r+1) j l : ℝ) ≤ H := by
          unfold primeShifts
          rw [Nat.cast_sub (by simpa only [← Nat.add_assoc] using hpN), Nat.add_assoc]
          exact hwidth.trans (hcomp.trans hH)
        exact min_eq_left (Nat.cast_le.mp h)
      have hdF : (fun k => (d j k).val) = primeShifts (r+1) j := funext hd'
      have hlog0 : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
      have hsl := primeShifts_slab (j := j) hlog0 hK hτ (v := v) (c := c) hjbox
        (hlog j hjLt hjY hjbox) hτv hjslab
      change g j ∈ T.sigma _
      refine Finset.mem_sigma.mpr ⟨?_,?_⟩
      · change d j ∈ T
        apply Finset.mem_filter.mpr
        refine ⟨(mem_orderedShiftBox _).mpr ?_, ?_⟩
        · rw [hdF]
          exact primeShifts_ordered (r+1) j
        · rw [← shiftWeight_eq]
          simpa only [hd'] using hsl
      · change primeAt j ∈ tuplePrimeRoots X (fun k => (d j k).val)
        rw [hdF]
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_, primeAt_prime j,
          primeShifts_prime (r+1) j⟩
        exact_mod_cast hY.trans_le hjY
    · intro j _ k _ he
      exact primeAt_strict.injective (congrArg (fun t : Σ _ : Fin (r+1) → Fin (H+1), ℕ => t.2) he)
  rw [Finset.card_sigma] at hcard
  change F.card ≤ ⌈Y⌉₊ + ∑ d ∈ T, (tuplePrimeRoots X (fun j => (d j).val)).card
  rw [← Finset.card_filter_add_card_filter_not (s := F) good]
  omega

private theorem tuple_sum_on_slab_le {r H X : ℕ} (v : Fin (r+1) → ℝ)
    (j : Fin (r+1)) (hj : shiftWeight v j ≠ 0) {c W A C δ : ℝ}
    (hW : 0 ≤ W) (hA : 0 ≤ A) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hcard : (2*W/|shiftWeight v j|+1) ≤ δ*((H+1 : ℕ) : ℝ))
    (hupper : ∀ d ∈ sieveBox r H, ((tuplePrimeRoots X (fun j => (d j).val)).card : ℝ) ≤
      A * tupleSingularSeries (fun j => (d j).val))
    (hmoment : ∑ d ∈ sieveBox r H, (tupleSingularSeries (fun j => (d j).val))^2 ≤
      C * ((H+1 : ℕ) : ℝ)^(r+1)) :
    (∑ d ∈ sieveSlab (H := H) v c W, (tuplePrimeRoots X (fun j => (d j).val)).card : ℝ) ≤
      A * (Real.sqrt (δ*C)*((H+1 : ℕ) : ℝ)^(r+1)) := by
  classical
  let S := sieveSlab (H := H) v c W
  let T := sieveBox r H
  have hST : S ⊆ T := Finset.filter_subset ..
  have hSsub : S ⊆ Finset.univ.filter (fun d : Fin (r+1) → Fin (H+1) =>
      |(∑ k, shiftWeight v k * (d k).val) - c| ≤ W) := by
    intro d hd
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hd).2⟩
  have hS := (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card hSsub)
  have hS' := hS.trans (affine_shift_box_card_le j hj hW)
  have hb : (S.card : ℝ) ≤ δ * ((H+1 : ℕ) : ℝ)^(r+1) := by
    have he := hS'.trans (mul_le_mul_of_nonneg_left hcard (by positivity))
    rw [pow_succ]
    linarith only [he, show ((H+1 : ℕ) : ℝ)^r * (δ * ((H+1 : ℕ) : ℝ)) =
      δ * (((H+1 : ℕ) : ℝ)^r * ((H+1 : ℕ) : ℝ)) by ring]
  have Hsum := sum_slab_weights_le hST (w := fun d => tupleSingularSeries (fun j => (d j).val))
    hδ (by positivity) hC hb hmoment
  push_cast
  calc
    _ ≤ ∑ d ∈ S, A * tupleSingularSeries (fun j => (d j).val) :=
      Finset.sum_le_sum fun d hd => hupper d (hST hd)
    _ = _ := by rw [← Finset.mul_sum]
    _ ≤ _ := by simpa only [Nat.cast_add, Nat.cast_one] using mul_le_mul_of_nonneg_left Hsum hA


/-- Lemma 5 follows from the uniform upper-bound sieve and the two
classical estimates for the singular series and the totient ratio.
The rank cutoff is the prime of rank N. The omitted roots are below
X/(log X)^2, so their count is negligible even before a prime-counting bound. -/
theorem primeSlabAntiConcentration_of_selberg
    (hpnt : PrimeRankAsymptotic) (hsieve : SelbergTupleUpperBound)
    (hmajor : TupleSingularSeriesMajorant) (hmean : TotientRatioPowerMean) :
    PrimeSlabAntiConcentration := by
  intro R hR K hK
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hR.ne'
  intro v hv
  obtain ⟨j,hj⟩ : ∃ j, shiftWeight v j ≠ 0 := by
    classical
    by_contra! h
    exact shiftWeight_ne_zero hv (funext h)
  let b := |shiftWeight v j|
  have hb : 0 < b := abs_pos.mpr hj
  obtain ⟨A,hA,hS⟩ := hsieve (r+1) (by omega)
  obtain ⟨M,hM,hMom⟩ := tuple_singular_series_second_moment hmajor hmean r
  let C₀ := 2 * ((r+1 : ℕ) : ℝ) * K
  have hC₀ : 0 < C₀ := by positivity
  let D := C₀+2
  have hD : 0 < D := by positivity
  let B := (4/b+1)/C₀
  have hB : 0 < B := by positivity
  let C := A * Real.sqrt (B*M) * D^(r+1)
  have hC : 0 ≤ C := by positivity
  refine ⟨2*C,by positivity,?_⟩
  intro c η hη _ δ hδ
  let τ := η / (1 + (∑ h, |v h|) * K)
  have hτ : 0 < τ := by positivity
  have hτv : (∑ h, |v h|) * K * τ ≤ η := by
    let V : ℝ := (∑ h, |v h|) * K
    have hV : 0 ≤ V := by positivity
    change V * (η/(1+V)) ≤ η
    rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < 1+V)]
    linarith
  let X (N : ℕ) := primeAt N
  let L (N : ℕ) := Real.log (X N : ℝ)
  let Y (N : ℕ) := (X N : ℝ) / (L N)^2
  have hXtop : Tendsto X atTop atTop := primeAt_strict.tendsto_atTop
  have hXt : Tendsto (fun N => (X N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hXtop
  have hLt : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp hXt
  have hL0 (N : ℕ) : 0 < L N :=
    Real.log_pos (by exact_mod_cast (primeAt_prime N).one_lt)
  have hX0 (N : ℕ) : (0 : ℝ) < X N := by exact_mod_cast (primeAt_prime N).pos
  have hbase : Tendsto (fun N => ((X N : ℝ) / L N) / N) atTop (𝓝 1) := by
    have h := hpnt.inv₀ one_ne_zero
    simpa only [inv_div, inv_one] using h
  have hY : Tendsto (fun N => Y N / N) atTop (𝓝 0) := by
    have H := hbase.mul (tendsto_inv_atTop_zero.comp hLt)
    rw [mul_zero] at H
    exact H.congr (fun N => by
      change ((X N : ℝ) / L N / N) * (L N)⁻¹ = (X N : ℝ) / (L N)^2 / N
      ring)
  have hceil : Tendsto (fun N => (⌈Y N⌉₊ : ℝ) / N) atTop (𝓝 0) := by
    have H := hY.add (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    rw [add_zero] at H
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hY H
    · exact Eventually.of_forall fun N => div_le_div_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg _)
    · apply Eventually.of_forall
      intro N
      change (⌈Y N⌉₊ : ℝ) / N ≤ Y N / N + (N : ℝ)⁻¹
      rw [← one_div, ← add_div]
      exact div_le_div_of_nonneg_right (Nat.ceil_lt_add_one (by positivity : 0 ≤ Y N)).le
        (Nat.cast_nonneg _)
  have hsmall : Tendsto (fun N => C₀ * L N / (X N : ℝ)) atTop (𝓝 0) := by
    have H : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa only [mul_zero, Function.comp_apply, mul_div_assoc] using (H.comp hXt).const_mul C₀
  have hYsmall : Tendsto (fun N => (L N)^2 / (X N : ℝ)) atTop (𝓝 0) := by
    have H : Tendsto (fun x : ℝ => Real.log x ^ 2 / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
    exact H.comp hXt
  have hLower : Tendsto (fun N => 2 * Real.log (L N) / L N) atTop (𝓝 0) := by
    have H : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simpa only [mul_zero, Function.comp_apply, mul_div_assoc] using (H.comp hLt).const_mul 2
  have hUpper := tendsto_const_nhds.div_atTop hLt (a := Real.log 2)
  filter_upwards [hXtop.eventually hS, hLt.eventually_ge_atTop (max 1 (1/η)),
    hbase.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)),
    hceil.eventually (Iio_mem_nhds hδ), hsmall.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1/2)),
    hYsmall.eventually (Iio_mem_nhds (show (0:ℝ) < 1/((r+2 : ℕ):ℝ) by positivity)),
    hLower.eventually (Iio_mem_nhds hτ), hUpper.eventually (Iio_mem_nhds hτ),
    hXtop.eventually_ge_atTop 2, eventually_gt_atTop 0]
    with N hS' hL hratio hcut hshift hY' hlow hupp hX2 hN0
  let H := ⌈C₀ * L N⌉₊
  let W := 2*η*L N
  let T := sieveSlab (H := H) v (c*L N) W
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
  have hLpos := hL0 N
  have hshift' : C₀ * L N < X N / 2 := by
    have := (div_lt_iff₀ (hX0 N)).mp hshift
    linarith
  have hHlo : C₀ * L N ≤ H := Nat.le_ceil _
  have hHhi : (H : ℝ) < C₀ * L N + 1 := Nat.ceil_lt_add_one (by positivity)
  have hH' : H ≤ X N := by
    have hx : (2 : ℝ) ≤ X N := by exact_mod_cast hX2
    exact_mod_cast (show (H : ℝ) ≤ X N by linarith)
  have hHb : ((H+1 : ℕ) : ℝ) ≤ D * L N := by
    push_cast
    dsimp [D]
    have hOne : 1 ≤ L N := (le_max_left ..).trans hL
    nlinarith only [hHhi, hOne]
  have hYlo : ((r+2 : ℕ) : ℝ) < Y N := by
    have hx := (div_lt_iff₀ (hX0 N)).mp hY'
    have hR0 : 0 < ((r+2 : ℕ) : ℝ) := by positivity
    have hh : (L N)^2 < (X N : ℝ) / ((r+2 : ℕ) : ℝ) := by
      simpa only [one_div, div_eq_mul_inv, mul_comm, one_mul, mul_one] using hx
    apply (lt_div_iff₀ (sq_pos_of_pos hLpos)).mpr
    simpa only [mul_comm] using (lt_div_iff₀ hR0).mp hh
  have hlog (i : ℕ) (hi : i < N) (hiY : Y N ≤ (primeAt i : ℝ))
      (hibox : ∀ h, primeGapBlock (r+1) i h ≤ K) (l : Fin (r+1)) :
      |Real.log (primeAt (i+l.val) : ℝ) / L N - 1| ≤ τ := by
    have hXprime := primeAt_strict.monotone hi.le
    have hl := primeGapBlock_shift_le hK.le hX2 hXprime hibox
      (show 2*((r+1 : ℕ):ℝ)*K*Real.log (X N : ℝ) ≤ X N from hshift'.le.trans (by linarith [hX0 N]))
      l.val l.isLt.le
    have hcast : ((l.val : ℕ) : ℝ) ≤ ((r+1 : ℕ) : ℝ) := by exact_mod_cast l.isLt.le
    have hprod := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcast (by norm_num : (0 : ℝ) ≤ 2)) hK.le) hLpos.le
    have hval : (primeAt (i+l.val) : ℝ) ≤ 2*(X N : ℝ) := by
      have hh : (primeAt i : ℝ) ≤ X N := by exact_mod_cast hXprime
      change (primeAt (i+l.val) : ℝ) - primeAt i ≤ 2*(l.val : ℝ)*K*L N at hl
      linarith only [hl,hprod,hshift',hh,hX0 N]
    have hval0 : (0 : ℝ) < primeAt (i+l.val) := by exact_mod_cast (primeAt_prime _).pos
    have hup := (div_le_div_of_nonneg_right (Real.log_le_log hval0 hval) hLpos.le)
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (hX0 N).ne', add_div] at hup
    change _ ≤ Real.log 2 / L N + L N / L N at hup
    rw [div_self hLpos.ne'] at hup
    have hlow' := div_le_div_of_nonneg_right (Real.log_le_log
      (div_pos (hX0 N) (sq_pos_of_pos hLpos))
      (hiY.trans (Nat.cast_le.mpr (primeAt_strict.monotone (Nat.le_add_right i l.val))))) hLpos.le
    change Real.log ((X N : ℝ) / (L N)^2) / L N ≤ _ at hlow'
    rw [Real.log_div (hX0 N).ne' (sq_pos_of_pos hLpos).ne', Real.log_pow, sub_div] at hlow'
    change L N / L N - 2*Real.log (L N)/L N ≤ _ at hlow'
    rw [div_self hLpos.ne'] at hlow'
    exact abs_le.mpr ⟨by linarith only [hlow',hlow], by linarith only [hup,hupp]⟩
  have hcnt := primeSlab_count_le_tuple_sum (H := H) (N := N) (X := X N)
    (K := K) (η := η) (c := c) (Y := Y N) v hK.le hX2 le_rfl hYlo
    (show C₀ * L N ≤ X N from hshift'.le.trans (by linarith [hX0 N]))
    hHlo hτ.le hτv hlog
  have hupper (d : Fin (r+1) → Fin (H+1)) (hd : d ∈ sieveBox r H) :
      ((tuplePrimeRoots (X N) (fun j => (d j).val)).card : ℝ) ≤
        (A*((X N : ℝ)/(L N)^(r+2))) * tupleSingularSeries (fun j => (d j).val) :=
    hS' _ ((mem_orderedShiftBox _).mp hd) (fun j => (Nat.lt_succ_iff.mp (d j).isLt).trans hH')
  have hwidth : 2*W/|shiftWeight v j|+1 ≤ (B*η)*((H+1 : ℕ):ℝ) := by
    have hone : 1 ≤ η*L N := by
      have h := le_trans (le_max_right (1 : ℝ) (1/η)) hL
      exact (div_le_iff₀ hη).mp h |>.trans_eq (mul_comm _ _)
    have hcomp := mul_le_mul_of_nonneg_left
      (hHlo.trans (by exact_mod_cast Nat.le_succ H : (H : ℝ) ≤ ((H+1 : ℕ):ℝ)))
      (show 0 ≤ B*η by positivity)
    have he : (B*η)*(C₀*L N) = (4/b+1)*(η*L N) := by
      dsimp [B]
      field_simp [hC₀.ne']
      <;> ring
    rw [he] at hcomp
    dsimp [W]
    change 2 * (2*η*L N)/b + 1 ≤ _
    have heq : 2*(2*η*L N)/b = (4/b)*(η*L N) := by ring
    rw [heq]
    linarith only [hcomp, hone, show (4/b+1)*(η*L N) = (4/b)*(η*L N)+η*L N by ring]
  have hsum := tuple_sum_on_slab_le (H := H) (X := X N) v j hj (c := c*L N) (W := W)
    (A := A*((X N : ℝ)/L N^(r+2))) (C := M) (δ := B*η)
    (by positivity) (by positivity) hM (by positivity) hwidth hupper (hMom H)
  have hpower : (((H+1 : ℕ) : ℝ)^ (r+1)) ≤ (D*L N)^(r+1) :=
    pow_le_pow_left₀ (by positivity) hHb _
  have hscale : A*((X N : ℝ)/L N^(r+2)) *
        (Real.sqrt (B*η*M) * (D*L N)^(r+1)) =
      (C * Real.sqrt η) * ((X N : ℝ)/L N) := by
    rw [show B*η*M = (B*M)*η by ring, Real.sqrt_mul (mul_nonneg hB.le hM), mul_pow]
    dsimp [C]
    rw [show r+2=r+1+1 by omega, pow_succ]
    field_simp [hLpos.ne']
    <;> ring
  have hs : (∑ d ∈ T, (tuplePrimeRoots (X N) (fun j => (d j).val)).card : ℝ) ≤
      (C * Real.sqrt η) * ((X N : ℝ)/L N) := by
    rw [← hscale]
    exact hsum.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hpower (Real.sqrt_nonneg _)) (by positivity))
  change prefixMean (indicator (inPrimeSlab K v c η)) N ≤ 2*C*Real.sqrt η + δ
  rw [prefixMean_indicator_eq]
  have hcnt' := (Nat.cast_le (α := ℝ)).mpr hcnt
  push_cast at hcnt'
  change (prefixCount (inPrimeSlab K v c η) N : ℝ) ≤ ⌈Y N⌉₊ + _ at hcnt'
  apply (div_le_iff₀ hNpos).mpr
  have hcut' := (div_lt_iff₀ hNpos).mp hcut
  have hr' := (div_lt_iff₀ hNpos).mp hratio
  have hm := mul_le_mul_of_nonneg_left hr'.le
    (mul_nonneg hC (Real.sqrt_nonneg η))
  linarith only [hcnt', hs, hcut', hm,
    show (2*C*Real.sqrt η+δ)*(N:ℝ) = (C*Real.sqrt η)*(2*N)+δ*N by ring]

end
end PaperIII
