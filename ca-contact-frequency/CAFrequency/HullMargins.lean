module

public import CAFrequency.Counting
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open Set
open scoped BigOperators

namespace CAFrequency

noncomputable section

def leftSecantInf (x y : ℕ → ℝ) (i : ℕ) : ℝ :=
  sInf ((fun j => secant x y j i) '' Iio i)

def rightSecantSup (x y : ℕ → ℝ) (i : ℕ) : ℝ :=
  sSup (secant x y i '' Ioi i)

/-- The positive logarithmic support margin, with the vertex at index zero
weighted by zero. Secants run over the whole half-line. -/
def supportingMargin (x y : ℕ → ℝ) (i : ℕ) : ℝ :=
  (i : ℝ) * max (Real.log (leftSecantInf x y i) - Real.log (rightSecantSup x y i)) 0

theorem secant_pos {x y : ℕ → ℝ} (hx : StrictMono x) (hy : StrictMono y)
    {i j : ℕ} (hij : i < j) : 0 < secant x y i j :=
  div_pos (sub_pos.mpr (hy hij)) (sub_pos.mpr (hx hij))

theorem leftSecants_finite (x y : ℕ → ℝ) (i : ℕ) :
    ((fun j => secant x y j i) '' Iio i).Finite :=
  (finite_Iio i).image _

theorem sInf_leftSecants_pos {x y : ℕ → ℝ} (hx : StrictMono x) (hy : StrictMono y)
    {i : ℕ} {D : Set ℕ} (hD : D.Finite) (hne : D.Nonempty) (hleft : D ⊆ Iio i) :
    0 < sInf ((fun j => secant x y j i) '' D) := by
  obtain ⟨j, hj, hleast⟩ := Set.exists_min_image D (fun j => secant x y j i) hD hne
  have hmin : IsLeast ((fun j => secant x y j i) '' D) (secant x y j i) := by
    refine ⟨⟨j, hj, rfl⟩, ?_⟩
    rintro _ ⟨k, hk, rfl⟩
    exact hleast k hk
  rw [hmin.csInf_eq]
  exact secant_pos hx hy (hleft hj)

theorem leftSecantInf_pos {x y : ℕ → ℝ} (hx : StrictMono x) (hy : StrictMono y)
    {i : ℕ} (hi : 0 < i) : 0 < leftSecantInf x y i :=
  sInf_leftSecants_pos hx hy (finite_Iio i) ⟨0, hi⟩ Subset.rfl

/-- A global support at any vertex bounds all right secants at every vertex. -/
theorem rightSecants_bddAbove_of_contact {x y : ℕ → ℝ} (hx : StrictMono x) {u : ℕ}
    (h : IsContact x y u) (i : ℕ) : BddAbove (secant x y i '' Ioi i) := by
  obtain ⟨s, _, hs⟩ := h
  let d := y u + (x i - x u) * s - y i
  have hd : 0 ≤ d := sub_nonneg.mpr (hs i)
  refine ⟨s + d / (x (i + 1) - x i), ?_⟩
  intro a ha
  obtain ⟨j, hj, rfl⟩ := ha
  have hij : i < j := hj
  have hwidth : 0 < x j - x i := sub_pos.mpr (hx hij)
  have hnear : 0 < x (i + 1) - x i := sub_pos.mpr (hx (Nat.lt_succ_self _))
  have hgap : x (i + 1) - x i ≤ x j - x i :=
    sub_le_sub_right (hx.monotone (Nat.succ_le_of_lt hij)) _
  calc
    secant x y i j ≤ s + d / (x j - x i) := by
      apply (div_le_iff₀ hwidth).mpr
      dsimp [d]
      rw [add_mul, div_mul_cancel₀ _ hwidth.ne']
      linarith only [hs j, show (x j - x i) * s + (x i - x u) * s =
        (x j - x u) * s by ring, mul_comm s (x j - x i)]
    _ ≤ _ := add_le_add_right (div_le_div_of_nonneg_left hd hnear hgap) _

theorem rightSecantSup_pos {x y : ℕ → ℝ} (hx : StrictMono x) (hy : StrictMono y)
    {i : ℕ} (hb : BddAbove (secant x y i '' Ioi i)) : 0 < rightSecantSup x y i :=
  (secant_pos hx hy (Nat.lt_succ_self i)).trans_le
    (le_csSup hb ⟨i + 1, Nat.lt_succ_self i, rfl⟩)

/-- The initial vertex can be appended to a contact enumeration for purposes of
the hull, even when it is omitted from the contact count. -/
theorem isContact_zero_of_isContact {x y : ℕ → ℝ} (hx : StrictMono x) {u : ℕ}
    (h : IsContact x y u) : IsContact x y 0 := by
  obtain ⟨b, hb⟩ := rightSecants_bddAbove_of_contact hx h 0
  exact ⟨max b 0, (supports_iff_secants hx 0 _).mpr
    ⟨le_max_right _ _, fun j hj => by omega,
      fun j hj => (hb ⟨j, hj, rfl⟩).trans (le_max_left _ _)⟩⟩

theorem chord_supports_at_right {x y : ℕ → ℝ} (hx : StrictMono x) {u v : ℕ}
    (huv : u < v) (hs : Supports x y u (secant x y u v)) :
    Supports x y v (secant x y u v) := by
  refine ⟨hs.1, fun j => ?_⟩
  have he := secant_times_width (y := y) hx huv
  linarith only [hs.2 j, he, show (x j - x v) * secant x y u v =
    (x j - x u) * secant x y u v - (x v - x u) * secant x y u v by ring]

theorem leftSecantInf_eq_of_supporting_chord {x y : ℕ → ℝ} (hx : StrictMono x)
    {u v : ℕ} (huv : u < v) (hs : Supports x y v (secant x y u v)) :
    leftSecantInf x y v = secant x y u v := by
  apply IsLeast.csInf_eq
  refine ⟨⟨u, huv, rfl⟩, ?_⟩
  rintro _ ⟨j, hj, rfl⟩
  exact ((supports_iff_secants hx _ _).mp hs).2.1 j hj

theorem rightSecantSup_eq_of_supporting_chord {x y : ℕ → ℝ} (hx : StrictMono x)
    {u v : ℕ} (huv : u < v) (hs : Supports x y u (secant x y u v)) :
    rightSecantSup x y u = secant x y u v := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨v, huv, rfl⟩, ?_⟩
  rintro _ ⟨j, hj, rfl⟩
  exact ((supports_iff_secants hx _ _).mp hs).2.2 j hj

theorem interior_secants_straddle_chord {x y : ℕ → ℝ} (hx : StrictMono x)
    {u i v : ℕ} (h : AdjacentContacts x y u v) (hu : u < i) (hv : i < v) :
    secant x y u i < secant x y u v ∧ secant x y u v < secant x y i v := by
  let m := secant x y u v
  have hs := adjacent_chord_supports hx h
  have hd : y i < y u + (x i - x u) * m := by
    refine (hs.2 i).lt_of_ne (fun he => h.2.2.2 i hu hv ?_)
    refine ⟨m, hs.1, fun j => ?_⟩
    linarith only [hs.2 j, he, show (x j - x i) * m =
      (x j - x u) * m - (x i - x u) * m by ring]
  have he := secant_times_width (y := y) hx h.1
  constructor
  · exact (div_lt_iff₀ (sub_pos.mpr (hx hu))).mpr (by linarith only [hd, mul_comm m (x i - x u)])
  · apply (lt_div_iff₀ (sub_pos.mpr (hx hv))).mpr
    linarith only [he, hd, show m * (x v - x i) =
      (x v - x u) * m - (x i - x u) * m by ring]

theorem adjacent_face_endpoint_reversal_strict {x y : ℕ → ℝ} (hx : StrictMono x)
    {u v : ℕ} (h : AdjacentContacts x y u v) (hlen : u + 1 < v) :
    edgeSlope x y u < secant x y u v ∧ secant x y u v < edgeSlope x y (v - 1) := by
  refine ⟨(interior_secants_straddle_chord hx h (Nat.lt_succ_self _) hlen).1, ?_⟩
  simpa only [edgeSlope, show v - 1 + 1 = v by omega] using
    (interior_secants_straddle_chord hx h (i := v - 1) (by omega) (by omega)).2

theorem supportingMargin_eq_zero_at_interior {x y : ℕ → ℝ} (hx : StrictMono x)
    (hy : StrictMono y) {u i v : ℕ} (h : AdjacentContacts x y u v)
    (hu : u < i) (hv : i < v) : supportingMargin x y i = 0 := by
  have hb := rightSecants_bddAbove_of_contact hx h.2.1 i
  have hsplit := interior_secants_straddle_chord hx h hu hv
  have hl : leftSecantInf x y i ≤ secant x y u i :=
    csInf_le (leftSecants_finite x y i).bddBelow ⟨u, hu, rfl⟩
  have hr : secant x y i v ≤ rightSecantSup x y i :=
    le_csSup hb ⟨v, hv, rfl⟩
  have horder := hl.trans (hsplit.1.le.trans (hsplit.2.le.trans hr))
  have hlog := Real.log_le_log (leftSecantInf_pos hx hy (Nat.zero_lt_of_lt hu)) horder
  simp [supportingMargin, max_eq_right (sub_nonpos.mpr hlog)]

/-- The fitted slope on the elementary edge `[i,i+1]` is the chord slope of
the contact face containing that edge. The reference is included in `c`. -/
def fittedSlope (x y : ℕ → ℝ) (c : ℕ → ℕ) (hc : StrictMono c) (h0 : c 0 = 0) (i : ℕ) : ℝ :=
  let j := Classical.choose (index_in_contact_gap hc (show c 0 ≤ i by simp [h0]))
  secant x y (c j) (c (j + 1))

theorem fittedSlope_eq_secant {x y : ℕ → ℝ} {c : ℕ → ℕ} (hc : StrictMono c) (h0 : c 0 = 0)
    {i j : ℕ} (hL : c j ≤ i) (hR : i < c (j + 1)) :
    fittedSlope x y c hc h0 i = secant x y (c j) (c (j + 1)) := by
  let h := index_in_contact_gap hc (show c 0 ≤ i by simp [h0])
  let k := Classical.choose h
  have hk : c k ≤ i ∧ i < c (k + 1) := Classical.choose_spec h
  have he : k = j := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hkj | hjk
    · exact (not_lt_of_ge ((hc.monotone (Nat.succ_le_of_lt hkj)).trans hL)) hk.2
    · exact (not_lt_of_ge ((hc.monotone (Nat.succ_le_of_lt hjk)).trans hk.1)) hR
  change secant x y (c k) (c (k + 1)) = _
  rw [he]

/-- Covers the strict interior of a face, a genuine corner, and a collinear
contact. At a collinear contact the two fitted slopes are equal. -/
theorem supportingMargin_eq_logSlope_drop {x y : ℕ → ℝ} (hx : StrictMono x)
    (hy : StrictMono y) {contacts : ℕ → ℕ} (hc : StrictMono contacts)
    (h0 : contacts 0 = 0) (hface : ∀ j, AdjacentContacts x y (contacts j) (contacts (j + 1)))
    (i : ℕ) : supportingMargin x y (i + 1) = ((i + 1 : ℕ) : ℝ) *
      (Real.log (fittedSlope x y contacts hc h0 i) -
        Real.log (fittedSlope x y contacts hc h0 (i + 1))) := by
  obtain ⟨j, hL, hR⟩ := index_in_contact_gap hc (show contacts 0 ≤ i by simp [h0])
  rw [fittedSlope_eq_secant hc h0 hL hR]
  by_cases hb : i + 1 = contacts (j + 1)
  · have hs := adjacent_chord_supports hx (hface j)
    have ht := adjacent_chord_supports hx (hface (j + 1))
    have hs' := chord_supports_at_right hx (hface j).1 hs
    have hslope := ((supports_iff_secants hx _ _).mp hs').2.2 _ (hface (j + 1)).1
    have hlog := Real.log_le_log (secant_pos hx hy (hface (j + 1)).1) hslope
    rw [hb, fittedSlope_eq_secant hc h0 le_rfl (hface (j + 1)).1, supportingMargin,
      leftSecantInf_eq_of_supporting_chord hx (hface j).1 hs',
      rightSecantSup_eq_of_supporting_chord hx (hface (j + 1)).1 ht,
      max_eq_left (sub_nonneg.mpr hlog)]
  · have hi : i + 1 < contacts (j + 1) := by omega
    rw [fittedSlope_eq_secant hc h0 (hL.trans (Nat.le_succ i)) hi,
      supportingMargin_eq_zero_at_interior hx hy (hface j) (by omega) hi,
      sub_self, mul_zero]

theorem supportingMargin_le_adjacent {x y : ℕ → ℝ} (hx : StrictMono x)
    (hy : StrictMono y) {u : ℕ} (hu : IsContact x y u) (i : ℕ) :
    supportingMargin x y (i + 1) ≤ ((i + 1 : ℕ) : ℝ) *
      max (Real.log (edgeSlope x y i) - Real.log (edgeSlope x y (i + 1))) 0 := by
  have hl : leftSecantInf x y (i + 1) ≤ edgeSlope x y i :=
    csInf_le (leftSecants_finite x y _).bddBelow ⟨i, Nat.lt_succ_self i, rfl⟩
  have hr : edgeSlope x y (i + 1) ≤ rightSecantSup x y (i + 1) :=
    le_csSup (rightSecants_bddAbove_of_contact hx hu _) ⟨i + 2, Nat.lt_succ_self _, rfl⟩
  exact mul_le_mul_of_nonneg_left (max_le_max
    (sub_le_sub (Real.log_le_log (leftSecantInf_pos hx hy (Nat.succ_pos _)) hl)
      (Real.log_le_log (secant_pos hx hy (Nat.lt_succ_self _)) hr)) le_rfl) (by positivity)

private theorem sum_Ico_slope_differences (f : ℕ → ℝ) {u v : ℕ} (h : u ≤ v) :
    (∑ i ∈ Finset.Ico u v, (f (i + 1) - f i)) = f v - f u := by
  induction v, h using Nat.le_induction with
  | base => simp
  | succ v h ih =>
      rw [Finset.sum_Ico_succ_top h, ih]
      ring

theorem secant_eq_width_weighted {x y : ℕ → ℝ} (hx : StrictMono x) {u v : ℕ}
    (huv : u < v) : secant x y u v =
      (∑ i ∈ Finset.Ico u v, (x (i + 1) - x i) * edgeSlope x y i) / (x v - x u) := by
  change (y v - y u) / (x v - x u) = _
  congr 1
  calc
    y v - y u = ∑ i ∈ Finset.Ico u v, (y (i + 1) - y i) :=
      (sum_Ico_slope_differences y huv.le).symm
    _ = _ := Finset.sum_congr rfl fun i _ => (secant_times_width hx (Nat.lt_succ_self i)).symm

theorem secant_between_edgeSlopes {x y : ℕ → ℝ} (hx : StrictMono x) {u v : ℕ}
    (huv : u < v) {a b : ℝ} (h : ∀ i ∈ Finset.Ico u v,
      a ≤ edgeSlope x y i ∧ edgeSlope x y i ≤ b) :
    a ≤ secant x y u v ∧ secant x y u v ≤ b := by
  rw [secant_eq_width_weighted hx huv]
  have hw := sub_pos.mpr (hx huv)
  have hnonneg (i : ℕ) : 0 ≤ x (i + 1) - x i :=
    sub_nonneg.mpr (hx.monotone (Nat.le_succ i))
  constructor
  · apply (le_div_iff₀ hw).mpr
    rw [← sum_Ico_slope_differences x huv.le, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i hi => by
      simpa only [mul_comm a] using mul_le_mul_of_nonneg_left (h i hi).1 (hnonneg i))
  · apply (div_le_iff₀ hw).mpr
    rw [← sum_Ico_slope_differences x huv.le, Finset.mul_sum]
    exact Finset.sum_le_sum (fun i hi => by
      simpa only [mul_comm b] using mul_le_mul_of_nonneg_left (h i hi).2 (hnonneg i))

end

end CAFrequency
