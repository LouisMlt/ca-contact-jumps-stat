module

public import CAFrequency.LocalSecants
public import CAFrequency.ContactSaturation
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

/-! Paper III §7. State index i here is manuscript vertex i+1. -/
open Filter Set CAFrequency
open scoped Topology
namespace PaperIII
noncomputable section

def contact (x y : ℕ → ℝ) (i : ℕ) : Prop := 0 < i ∧ IsContact x y i

def density (x y : ℕ → ℝ) := prefixMean (indicator (contact x y))

/-- The guard is essential: the real supremum of an unbounded set is a
junk value. Both the reference and the infinite-right-slope case have H=0. -/
def margin (x y : ℕ → ℝ) (i : ℕ) : ℝ := by
  classical
  exact if 0 < i ∧ BddAbove (secant x y i '' Ioi i) then
    ((i : ℝ) + 1) * max (Real.log (leftSecantInf x y i) - Real.log (rightSecantSup x y i)) 0
  else 0

theorem margin_nonneg (x y : ℕ → ℝ) (i : ℕ) : 0 ≤ margin x y i := by
  unfold margin
  split
  · exact mul_nonneg (by positivity) (le_max_right ..)
  · exact le_rfl

variable {x y : ℕ → ℝ} (hx : StrictMono x) (hy : StrictMono y)
include hx hy

theorem margin_eq_of_contact {i : ℕ} (h : contact x y i) :
    margin x y i = ((i : ℝ) + 1) *
      (Real.log (leftSecantInf x y i) - Real.log (rightSecantSup x y i)) := by
  have hb := rightSecants_bddAbove_of_contact hx h.2 i
  have hr : rightSecantSup x y i ≤ leftSecantInf x y i := by
    cases i with
    | zero => exact (lt_irrefl _ h.1).elim
    | succ i => exact (isContact_iff_secantExtrema hx hy i hb).mp h.2
  rw [margin, ite_eq_left ⟨h.1, hb⟩, max_eq_left
    (sub_nonneg.mpr (Real.log_le_log (rightSecantSup_pos hx hy hb) hr))]

theorem contact_of_margin_pos {i : ℕ} (h : 0 < margin x y i) : contact x y i := by
  unfold margin at h
  split at h
  · rename_i hi
    refine ⟨hi.1, ?_⟩
    have hl := leftSecantInf_pos hx hy hi.1
    have hr := rightSecantSup_pos hx hy hi.2
    have he : rightSecantSup x y i ≤ leftSecantInf x y i := by
      by_contra! hlt
      rw [max_eq_right (sub_nonpos.mpr (Real.log_le_log hl hlt.le)), mul_zero] at h
      exact lt_irrefl _ h
    cases i with
    | zero => exact (lt_irrefl _ hi.1).elim
    | succ i => exact (isContact_iff_secantExtrema hx hy i hi.2).mpr he
  · exact (lt_irrefl _ h).elim

/-- Pack the ordered log-support intervals. Only their positive lengths
matter here. There is no assumption on the existence of a next face. -/
theorem pack_margins (s : Finset ℕ) (N : ℕ) (L U : ℝ) (hlu : L ≤ U)
    (hs : ∀ i ∈ s, 0 < margin x y i → i < N ∧
      L ≤ Real.log (rightSecantSup x y i) ∧ Real.log (leftSecantInf x y i) ≤ U) :
    ∑ i ∈ s, margin x y i ≤ (N : ℝ) * (U - L) := by
  classical
  induction s using Finset.induction_on_max generalizing L with
  | empty => simpa using mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (sub_nonneg.mpr hlu)
  | @insert i s hmax ih =>
    have hnot : i ∉ s := fun hi => lt_irrefl _ (hmax _ hi)
    rw [Finset.sum_insert hnot]
    have hs' := fun j hj => hs j (Finset.mem_insert.mpr (Or.inr hj))
    rcases (margin_nonneg x y i).eq_or_lt with he | hp
    · rw [← he, zero_add]
      exact ih L hlu hs'
    obtain ⟨hi, hl, hu⟩ := hs i (Finset.mem_insert_self ..) hp
    have hc := contact_of_margin_pos hx hy hp
    have hb := ih (Real.log (leftSecantInf x y i)) hu (by
      intro j hj hjp
      obtain ⟨hjN, _, hjU⟩ := hs' j hj hjp
      have hji := hmax j hj
      have hsec : leftSecantInf x y i ≤ secant x y j i :=
        csInf_le (leftSecants_finite x y i).bddBelow ⟨j, hji, rfl⟩
      have hr : secant x y j i ≤ rightSecantSup x y j :=
        le_csSup (rightSecants_bddAbove_of_contact hx (contact_of_margin_pos hx hy hjp).2 j)
          ⟨i, hji, rfl⟩
      exact ⟨hjN, Real.log_le_log (leftSecantInf_pos hx hy hc.1) (hsec.trans hr), hjU⟩)
    rw [margin_eq_of_contact hx hy hc] at hp ⊢
    have hN : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
    have hd := pos_of_mul_pos_right hp (by positivity)
    linarith only [hb, mul_le_mul_of_nonneg_right hN hd.le,
      mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) N)]

def Slow (s : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop, ∀ j, m ≤ j → j ≤ 2*m+1 → |s j - s m| ≤ ε

theorem margin_half (hs : Slow (fun i => Real.log (edgeSlope x y i)))
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ N : ℕ in atTop,
    ∑ i ∈ Finset.Ico (N/2+1) N, margin x y i ≤ (N : ℝ) * (2 * ε) := by
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (hs ε he)
  filter_upwards [eventually_ge_atTop (2*J)] with N hN
  let s := fun i => Real.log (edgeSlope x y i)
  let m := N/2
  have h (j : ℕ) (hj : m ≤ j) (h' : j < N) : |s j - s m| ≤ ε :=
    hJ m (by unfold m; omega) j hj (by unfold m; omega)
  rw [show 2 * ε = s m + ε - (s m - ε) by ring]
  apply pack_margins hx hy _ _ _ _ (by linarith)
  intro i hi hp
  obtain ⟨hi₀, hi₁⟩ := Finset.mem_Ico.mp hi
  have hc := contact_of_margin_pos hx hy hp
  have hb := rightSecants_bddAbove_of_contact hx hc.2 i
  have hri : s i ≤ Real.log (rightSecantSup x y i) :=
    Real.log_le_log (secant_pos hx hy (Nat.lt_succ_self _))
      (le_csSup hb ⟨i+1, Nat.lt_succ_self _, rfl⟩)
  have hli : Real.log (leftSecantInf x y i) ≤ s (i-1) := by
    apply Real.log_le_log (leftSecantInf_pos hx hy hc.1)
    unfold edgeSlope
    rw [Nat.sub_add_cancel hc.1]
    exact csInf_le (leftSecants_finite x y i).bddBelow ⟨i-1, by simp; omega, rfl⟩
  have hm : m + 1 ≤ i := hi₀
  exact ⟨hi₁, le_trans (by linarith [(abs_le.mp (h i (by omega) hi₁)).1]) hri,
    hli.trans (by linarith [(abs_le.mp (h (i-1) (by omega) (by omega))).2])⟩

omit hx hy in
theorem mean_zero_of_half {f : ℕ → ℝ} (hf : ∀ i, 0 ≤ f i)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ∑ i ∈ Finset.Ico (N/2+1) N, f i ≤ (N : ℝ) * (2 * ε)) :
    Tendsto (prefixMean f) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨J, hJ⟩ := eventually_atTop.mp (h (ε/16) (by positivity))
  let C := ∑ i ∈ Finset.range (J+4), f i
  have bound (N : ℕ) : ∑ i ∈ Finset.range N, f i ≤ C + ε/2 * N := by
    induction N using Nat.strong_induction_on with
    | h N ih =>
      by_cases hN : N < J+4
      · exact le_add_of_le_of_nonneg (Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono hN.le) (fun i _ _ => hf i)) (by positivity)
      have hd : 4 * ((N/2+1 : ℕ) : ℝ) ≤ 3 * (N : ℝ) := by
        exact_mod_cast (show 4*(N/2+1) ≤ 3*N by omega)
      rw [← Finset.sum_range_add_sum_Ico f (show N/2+1 ≤ N by omega)]
      linarith only [ih (N/2+1) (by omega), hJ N (by omega), mul_le_mul_of_nonneg_left hd he.le]
  have hc := tendsto_const_nhds.div_atTop (a := C) (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hc.eventually (Iio_mem_nhds (show (0:ℝ) < ε/2 by positivity)),
    eventually_gt_atTop 0] with N hN hp
  have hpos : (0:ℝ) < N := by exact_mod_cast hp
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ prefixMean f N from
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hf i)), prefixMean,
    mul_comm, ← div_eq_mul_inv, div_lt_iff₀ hpos]
  have := (div_lt_iff₀ hpos).mp (show C / (N:ℝ) < ε/2 from hN)
  linarith only [this, bound N]

theorem mean_margin_zero (hs : Slow (fun i => Real.log (edgeSlope x y i))) :
    Tendsto (prefixMean (margin x y)) atTop (𝓝 0) :=
  mean_zero_of_half (margin_nonneg x y) fun _ he => margin_half hx hy hs he

end
end PaperIII
