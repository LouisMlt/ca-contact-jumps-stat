module

public import BorelRenewal.Hull
public import Mathlib.Analysis.Convex.Slope
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set

@[expose] public section

namespace BorelRenewal

/-- Every finite concave function on the entire line has an affine support at each point. -/
theorem concave_univ_support {g : ℝ → ℝ} (hg : ConcaveOn ℝ univ g) (x : ℝ) :
    ∃ s : ℝ, ∀ y, g y ≤ g x + (y - x) * s := by
  let r := (fun y : ℝ => (g y - g x) / (y - x)) '' Ioi x
  have cross (y w : ℝ) (hy : y < x) (hw : x < w) :
      (g w - g x) / (w - x) ≤ (g y - g x) / (y - x) := by
    have h := hg.slope_anti_adjacent (mem_univ y) (mem_univ w) hy hw
    calc
      _ ≤ (g x - g y) / (x - y) := h
      _ = _ := by rw [← neg_sub (g x) (g y), ← neg_sub x y, neg_div_neg_eq]
  have hrne : r.Nonempty := ⟨_, x + 1, by simp, rfl⟩
  have hrbd : BddAbove r := by
    refine ⟨(g (x - 1) - g x) / (x - 1 - x), ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact cross _ y (by linarith) hy
  refine ⟨sSup r, fun y => ?_⟩
  rcases lt_trichotomy y x with hy | rfl | hy
  · have hs : sSup r ≤ (g y - g x) / (y - x) := by
      apply csSup_le hrne
      rintro _ ⟨w, hw, rfl⟩
      exact cross y w hy hw
    have hm := (le_div_iff_of_neg (sub_neg.mpr hy)).mp hs
    rw [mul_comm] at hm
    linarith only [hm]
  · simp
  · have hs : (g y - g x) / (y - x) ≤ sSup r := le_csSup hrbd ⟨y, hy, rfl⟩
    have hm := (div_le_iff₀ (sub_pos.mpr hy)).mp hs
    rw [mul_comm] at hm
    linarith only [hm]

/-- Intercept-slope pairs for affine majorants of every integer datum. -/
def affineMajorants (z : ℤ → ℝ) : Set (ℝ × ℝ) :=
  {p | ∀ i : ℤ, z i ≤ p.1 + p.2 * (i : ℝ)}

noncomputable def globalHull (z : ℤ → ℝ) (x : ℝ) : ℝ :=
  sInf ((fun p : ℝ × ℝ => p.1 + p.2 * x) '' affineMajorants z)

private theorem majorant_values_bddBelow (z : ℤ → ℝ) (x : ℝ) :
    BddBelow ((fun p : ℝ × ℝ => p.1 + p.2 * x) '' affineMajorants z) := by
  let j : ℤ := ⌊x⌋
  let b := x - (j : ℝ)
  have hb : 0 ≤ b := sub_nonneg.mpr (Int.floor_le x)
  have hb1 : b ≤ 1 := by linarith [Int.lt_floor_add_one x]
  refine ⟨(1 - b) * z j + b * z (j + 1), ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  have hh := add_le_add (mul_le_mul_of_nonneg_left (hp j) (sub_nonneg.mpr hb1))
    (mul_le_mul_of_nonneg_left (hp (j + 1)) hb)
  have he : (1 - b) * (p.1 + p.2 * (j : ℝ)) + b * (p.1 + p.2 * ((j + 1 : ℤ) : ℝ)) =
      p.1 + p.2 * x := by
    dsimp [b]
    push_cast
    ring
  exact hh.trans_eq he

theorem globalHull_le_affine {z : ℤ → ℝ} {p : ℝ × ℝ}
    (hp : p ∈ affineMajorants z) (x : ℝ) :
    globalHull z x ≤ p.1 + p.2 * x :=
  csInf_le (majorant_values_bddBelow z x) ⟨p, hp, rfl⟩

/-- The lower envelope of affine supports is the least global concave majorant. -/
theorem globalHull_least {z : ℤ → ℝ} (hz : (affineMajorants z).Nonempty) :
    ConcaveOn ℝ univ (globalHull z) ∧ (∀ i : ℤ, z i ≤ globalHull z i) ∧
      ∀ g : ℝ → ℝ, ConcaveOn ℝ univ g → (∀ i : ℤ, z i ≤ g i) →
        ∀ x, globalHull z x ≤ g x := by
  have hne (x : ℝ) : ((fun p : ℝ × ℝ => p.1 + p.2 * x) '' affineMajorants z).Nonempty :=
    hz.image _
  refine ⟨⟨convex_univ, ?_⟩, ?_, ?_⟩
  · intro x _ y _ a b ha hb hab
    change a * globalHull z x + b * globalHull z y ≤ globalHull z (a * x + b * y)
    apply le_csInf (hne _)
    rintro _ ⟨p, hp, rfl⟩
    have hh := add_le_add (mul_le_mul_of_nonneg_left (globalHull_le_affine hp x) ha)
      (mul_le_mul_of_nonneg_left (globalHull_le_affine hp y) hb)
    have he : a * (p.1 + p.2 * x) + b * (p.1 + p.2 * y) =
        p.1 + p.2 * (a * x + b * y) := by linear_combination p.1 * hab
    exact hh.trans_eq he
  · intro i
    apply le_csInf (hne i)
    rintro _ ⟨p, hp, rfl⟩
    exact hp i
  · intro g hg hgz x
    obtain ⟨s, hs⟩ := concave_univ_support hg x
    have hp : (g x - s * x, s) ∈ affineMajorants z := by
      intro i
      have he : g x - s * x + s * (i : ℝ) = g x + ((i : ℝ) - x) * s := by ring
      exact (hgz i).trans ((hs i).trans_eq he.symm)
    exact (globalHull_le_affine hp x).trans_eq (by dsimp; ring)

theorem globalHull_contact_iff {z : ℤ → ℝ} (hz : (affineMajorants z).Nonempty) (k : ℤ) :
    SupportContact z univ k ↔ globalHull z k = z k := by
  constructor
  · rintro ⟨_, s, hs⟩
    have hp : (z k - s * (k : ℝ), s) ∈ affineMajorants z := by
      intro i
      have he : z k - s * (k : ℝ) + s * (i : ℝ) =
          z k + ((i : ℝ) - k) * s := by ring
      exact (hs i (mem_univ _)).trans_eq he.symm
    exact ((globalHull_le_affine hp k).trans_eq (by dsimp; ring)).antisymm
      ((globalHull_least hz).2.1 k)
  · intro he
    obtain ⟨s, hs⟩ := concave_univ_support (globalHull_least hz).1 (k : ℝ)
    refine ⟨mem_univ _, s, fun i _ => ?_⟩
    rw [← he]
    exact ((globalHull_least hz).2.1 i).trans (hs i)

theorem affineMajorants_nonempty_of_bddAbove {z : ℤ → ℝ} (hz : BddAbove (range z)) :
    (affineMajorants z).Nonempty := by
  obtain ⟨c, hc⟩ := hz
  refine ⟨(c, 0), fun i => ?_⟩
  simpa using hc (mem_range_self i)

/-- Contacts at every vertex in a fixed finite pattern stabilize in a common window. -/
theorem global_contacts_stabilize_on_finset {z : ℤ → ℝ}
    (hz : (affineMajorants z).Nonempty) (F : Finset ℤ) :
    ∃ R : ℕ, ∀ Q ≥ R, ∀ k ∈ F,
      SupportContact z (Icc (-(Q : ℤ)) (Q : ℤ)) k ↔ globalHull z k = z k := by
  let r (k : ℤ) := Classical.choose (supportContact_eventually_stabilizes z k)
  refine ⟨F.sup (fun k => r k + k.natAbs), fun Q hQ k hk => ?_⟩
  have hbound : r k + k.natAbs ≤ Q :=
    (Finset.le_sup (f := fun k => r k + k.natAbs) hk).trans hQ
  have hr : 0 ≤ (r k : ℤ) := by positivity
  have hQ' : (r k : ℤ) + (k.natAbs : ℤ) ≤ (Q : ℤ) := by exact_mod_cast hbound
  have hkhi : k ≤ (k.natAbs : ℤ) := Int.le_natAbs
  have hklo : -(k.natAbs : ℤ) ≤ k := by
    have h := Int.le_natAbs (a := -k)
    rw [Int.natAbs_neg] at h
    omega
  have hstab := Classical.choose_spec (supportContact_eventually_stabilizes z k) (r k) le_rfl
  rw [← globalHull_contact_iff hz k]
  constructor
  · intro hw
    exact hstab.mp (supportContact_mono_domain ⟨by omega, by omega⟩
      (Icc_subset_Icc (by omega) (by omega)) hw)
  · exact supportContact_mono_domain ⟨by omega, by omega⟩ (subset_univ _)

end BorelRenewal
