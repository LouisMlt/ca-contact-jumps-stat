module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace CAFrequency

open Set

noncomputable section

/-- The edge index is its left vertex index. -/
def secant (x y : ℕ → ℝ) (u v : ℕ) : ℝ :=
  (y v - y u) / (x v - x u)

def edgeSlope (x y : ℕ → ℝ) (u : ℕ) : ℝ := secant x y u (u + 1)

def Supports (x y : ℕ → ℝ) (u : ℕ) (s : ℝ) : Prop :=
  0 ≤ s ∧ ∀ j, y j ≤ y u + (x j - x u) * s

def IsContact (x y : ℕ → ℝ) (u : ℕ) : Prop := ∃ s, Supports x y u s

def AdjacentContacts (x y : ℕ → ℝ) (u v : ℕ) : Prop :=
  u < v ∧ IsContact x y u ∧ IsContact x y v ∧
    ∀ j, u < j → j < v → ¬ IsContact x y j

theorem secant_times_width {x y : ℕ → ℝ} (hx : StrictMono x) {u v : ℕ} (huv : u < v) :
    (x v - x u) * secant x y u v = y v - y u := by
  unfold secant
  exact mul_div_cancel₀ _ (sub_ne_zero.mpr (hx huv).ne')

theorem supports_iff_secants {x y : ℕ → ℝ} (hx : StrictMono x) (u : ℕ) (s : ℝ) :
    Supports x y u s ↔
    0 ≤ s ∧ (∀ j < u, s ≤ secant x y j u) ∧ (∀ j > u, secant x y u j ≤ s) := by
  constructor
  · rintro ⟨hs, h⟩
    refine ⟨hs, fun j hj => ?_, fun j hj => ?_⟩
    · rw [secant, le_div_iff₀ (sub_pos.mpr (hx hj))]
      linarith only [h j, show (x j - x u) * s = -(s * (x u - x j)) by ring]
    · rw [secant, div_le_iff₀ (sub_pos.mpr (hx hj))]
      linarith only [h j, mul_comm s (x j - x u)]
  · rintro ⟨hs, hl, hr⟩
    refine ⟨hs, fun j => ?_⟩
    rcases lt_trichotomy j u with h | rfl | h
    · have hp := (le_div_iff₀ (sub_pos.mpr (hx h))).mp (hl j h)
      linarith only [hp, show (x j - x u) * s = -(s * (x u - x j)) by ring]
    · simp
    · have hp := (div_le_iff₀ (sub_pos.mpr (hx h))).mp (hr j h)
      linarith only [hp, mul_comm s (x j - x u)]

/-- Adjacent contacts force a globally supporting chord. The finite maximization over
the intervening indices is essential for this direction. -/
theorem adjacent_chord_supports {x y : ℕ → ℝ} (hx : StrictMono x) {u v : ℕ}
    (h : AdjacentContacts x y u v) : Supports x y u (secant x y u v) := by
  let s := secant x y u v
  obtain ⟨l, hl⟩ := h.2.1
  obtain ⟨r, hr⟩ := h.2.2.1
  have hls : s ≤ l := ((supports_iff_secants hx u l).1 hl).2.2 v h.1
  have hrs : r ≤ s := ((supports_iff_secants hx v r).1 hr).2.1 u h.1
  have he : (x v - x u) * s = y v - y u := secant_times_width hx h.1
  refine ⟨hr.1.trans hrs, fun j => ?_⟩
  have hleft (i) (hi : i ≤ u) : y i ≤ y u + (x i - x u) * s :=
    (hl.2 i).trans (add_le_add le_rfl
      (mul_le_mul_of_nonpos_left hls (sub_nonpos.mpr (hx.monotone hi))))
  have hright (i) (hi : v ≤ i) : y i ≤ y u + (x i - x u) * s := by
    have hh := (hr.2 i).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hrs (sub_nonneg.mpr (hx.monotone hi))))
    linarith only [he, hh, show (x i - x u) * s =
      (x i - x v) * s + (x v - x u) * s by ring]
  by_cases hju : j ≤ u
  · exact hleft j hju
  by_cases hjv : v ≤ j
  · exact hright j hjv
  by_contra hj
  let f (i : ℕ) := y i - (x i - x u) * s
  have hne : (Finset.Icc u v).Nonempty := ⟨u, Finset.mem_Icc.mpr ⟨le_rfl, h.1.le⟩⟩
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (Finset.Icc u v) f hne
  have hgt : y u < f m := (show y u < f j by dsimp [f]; linarith).trans_le
    (hmax j (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  have hmu : u < m := by
    have := (Finset.mem_Icc.mp hm).1
    by_contra hh
    have hm' : m = u := by omega
    simp [hm', f] at hgt
  have hmv : m < v := by
    have := (Finset.mem_Icc.mp hm).2
    by_contra hh
    have hm' : m = v := by omega
    rw [hm'] at hgt
    dsimp [f] at hgt
    linarith only [he, hgt]
  apply h.2.2.2 m hmu hmv
  refine ⟨s, hr.1.trans hrs, fun i => ?_⟩
  have hh : f i ≤ f m := by
    by_cases hi : i ≤ u
    · exact (show f i ≤ y u by dsimp [f]; linarith only [hleft i hi]).trans hgt.le
    by_cases hi' : v ≤ i
    · exact (show f i ≤ y u by dsimp [f]; linarith only [hright i hi']).trans hgt.le
    exact hmax i (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  dsimp [f] at hh
  linarith only [hh, show (x i - x m) * s =
    (x i - x u) * s - (x m - x u) * s by ring]

/-- Weak endpoint reversal is enough for both direct charging and ties. -/
theorem adjacent_face_endpoint_reversal {x y : ℕ → ℝ} (hx : StrictMono x) {u v : ℕ}
    (h : AdjacentContacts x y u v) :
    edgeSlope x y u ≤ secant x y u v ∧ secant x y u v ≤ edgeSlope x y (v - 1) := by
  have hs := adjacent_chord_supports hx h
  have hz : (v - 1) + 1 = v := by have := h.1; omega
  refine ⟨((supports_iff_secants hx u _).1 hs).2.2 _ (Nat.lt_succ_self _), ?_⟩
  have he := secant_times_width (y := y) hx h.1
  have hright : Supports x y v (secant x y u v) := by
    refine ⟨hs.1, fun i => ?_⟩
    linarith only [hs.2 i, he, show (x i - x v) * secant x y u v =
      (x i - x u) * secant x y u v - (x v - x u) * secant x y u v by ring]
  unfold edgeSlope
  rw [hz]
  exact ((supports_iff_secants hx v _).1 hright).2.1 _ (by omega)

theorem supports_both_endpoints {x y : ℕ → ℝ} (hx : StrictMono x) {u v : ℕ} (huv : u < v)
    (h : Supports x y u (secant x y u v)) : IsContact x y u ∧ IsContact x y v := by
  refine ⟨⟨_, h⟩, secant x y u v, h.1, fun i => ?_⟩
  have he := secant_times_width (y := y) hx huv
  linarith only [h.2 i, he, show (x i - x v) * secant x y u v =
    (x i - x u) * secant x y u v - (x v - x u) * secant x y u v by ring]

theorem support_of_slope_order {x y : ℕ → ℝ} (hx : StrictMono x) {u : ℕ}
    (h0 : 0 ≤ edgeSlope x y u)
    (hl : ∀ i < u, edgeSlope x y u ≤ edgeSlope x y i)
    (hr : ∀ i > u, edgeSlope x y i ≤ edgeSlope x y u) :
    Supports x y u (edgeSlope x y u) := by
  let s := edgeSlope x y u
  let f (i : ℕ) := y i - x i * s
  have hcmp (i : ℕ) : f (i + 1) - f i =
      (x (i + 1) - x i) * (edgeSlope x y i - s) := by
    have he := secant_times_width (y := y) hx (Nat.lt_succ_self i)
    change (x (i + 1) - x i) * edgeSlope x y i = _ at he
    dsimp [f]
    linear_combination -he
  have hL : ∀ i ≤ u, f i ≤ f u := by
    intro i hi
    have step (j) (hj : j < u) : f j ≤ f (j + 1) := by
      have hs := mul_nonneg (sub_nonneg.mpr (hx.monotone (Nat.le_succ j)))
        (sub_nonneg.mpr (hl j hj))
      linarith only [hcmp j, hs]
    have hh : ∀ j, i ≤ j → j ≤ u → f i ≤ f j := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ j _ ih => exact fun hju => (ih (by omega)).trans (step j (by omega))
    exact hh u hi le_rfl
  have hR (i : ℕ) (hi : u ≤ i) : f i ≤ f u := by
    induction i, hi using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih =>
      have hslope : edgeSlope x y i ≤ s := by
        rcases hi.lt_or_eq with h | rfl
        · exact hr i h
        · exact le_rfl
      have hs := mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (hx.monotone (Nat.le_succ i))) (sub_nonpos.mpr hslope)
      exact (show f (i + 1) ≤ f i by linarith only [hcmp i, hs]).trans ih
  refine ⟨h0, fun i => ?_⟩
  have hh : f i ≤ f u := (le_total i u).elim (hL i) (hR i)
  dsimp [f] at hh
  linarith only [hh, show (x i - x u) * s = x i * s - x u * s by ring]

theorem not_contact_of_increasing_slopes {x y : ℕ → ℝ} (hx : StrictMono x) {i : ℕ}
    (h : edgeSlope x y i < edgeSlope x y (i + 1)) : ¬ IsContact x y (i + 1) := by
  rintro ⟨s, hs⟩
  have hh := (supports_iff_secants hx (i + 1) s).1 hs
  exact (not_lt_of_ge ((hh.2.2 (i + 2) (by omega)).trans (hh.2.1 i (by omega)))) h

end

end CAFrequency
