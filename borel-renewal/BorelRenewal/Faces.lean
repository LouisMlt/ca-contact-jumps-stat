module

public import BorelRenewal.Coercivity
public import BorelRenewal.NoTies
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open Set MeasureTheory Filter

@[expose] public section

namespace BorelRenewal

def NextContact (z : ℤ → ℝ) (x y : ℤ) : Prop :=
  x < y ∧ SupportContact z univ x ∧ SupportContact z univ y ∧
    ∀ j, x < j → j < y → ¬ SupportContact z univ j

def FaceWord (z : ℤ → ℝ) (c : ℕ → ℤ) (k : ℕ) : Prop :=
  SupportContact z univ (c 0) ∧ ∀ i < k, NextContact z (c i) (c (i + 1))

theorem nextContact_unique_right {z : ℤ → ℝ} {x y y' : ℤ}
    (h : NextContact z x y) (h' : NextContact z x y') : y = y' := by
  rcases lt_trichotomy y y' with hh | hh | hh
  · exact (h'.2.2.2 y h.1 hh h.2.2.1).elim
  · exact hh
  · exact (h.2.2.2 y' h'.1 hh h'.2.2.1).elim

theorem nextContact_unique_left {z : ℤ → ℝ} {x x' y : ℤ}
    (h : NextContact z x y) (h' : NextContact z x' y) : x = x' := by
  rcases lt_trichotomy x x' with hh | hh | hh
  · exact (h.2.2.2 x' hh h'.1 h'.2.1).elim
  · exact hh
  · exact (h'.2.2.2 x hh h.1 h.2.1).elim

theorem chord_right_eq (z : ℤ → ℝ) {x y : ℤ} (hxy : x < y) :
    z x + ((y : ℝ) - x) * secant z x y = z y := by
  have hp : (0 : ℝ) < (y : ℝ) - x := sub_pos.mpr (by exact_mod_cast hxy)
  unfold secant
  field_simp
  ring

theorem supportingChord_no_inner_contact {z : ℤ → ℝ} (hnt : NoCollinearTriples z)
    {x j y : ℤ} (hxj : x < j) (hjy : j < y)
    (hline : ∀ i, z i ≤ z x + ((i : ℝ) - x) * secant z x y) :
    ¬ SupportContact z univ j := by
  intro hj
  have hs := (supportContact_iff_secants z univ j (mem_univ _) ⟨x, mem_univ _, hxj⟩
    ⟨y, mem_univ _, hjy⟩).mp hj x (mem_univ _) y (mem_univ _) hxj hjy
  let s := secant z x y
  have hx : ((x : ℝ) - j) < 0 := sub_neg.mpr (by exact_mod_cast hxj)
  have hy : (0 : ℝ) < (y : ℝ) - j := sub_pos.mpr (by exact_mod_cast hjy)
  have hq := chord_right_eq z (hxj.trans hjy)
  have hL : secant z j x ≤ s := by
    rw [secant, div_le_iff_of_neg hx]
    linarith only [hline j,
      show s * ((x : ℝ) - j) = -((j : ℝ) - x) * s by ring]
  have hR : s ≤ secant z j y := by
    rw [secant, le_div_iff₀ hy]
    linarith only [hline j, hq, show s * ((y : ℝ) - j) =
      ((y : ℝ) - x) * s - ((j : ℝ) - x) * s by ring]
  exact hnt x j y hxj hjy ((hL.trans hR).antisymm hs)

private theorem has_max_right_secant {z : ℤ → ℝ} (hz : CoercivePath z) (x : ℤ) :
    ∃ y, x < y ∧ ∀ t, x < t → secant z x t ≤ secant z x y := by
  let f (n : ℕ) := secant z x (x + ((n + 1 : ℕ) : ℤ))
  have hm : ∀ᶠ n : ℕ in atTop, z (x + n) - (n : ℝ) * f 0 ≤ z x :=
    (tendsto_atBot.1 (hz x (f 0)).1) (z x)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hm
  have he : ∀ᶠ n : ℕ in atTop, f n ≤ f 0 := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have hp := hN (n + 1) (by omega)
    unfold f secant
    change (z (x + ((n + 1 : ℕ) : ℤ)) - z x) /
      (((x + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) - (x : ℝ)) ≤ f 0
    have hd : (((x + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) - (x : ℝ)) =
        ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hd, div_le_iff₀ (by positivity), mul_comm (f 0)]
    linarith only [hp]
  obtain ⟨n, hn⟩ := exists_nat_argmax_of_eventually_le_initial he
  refine ⟨x + ((n + 1 : ℕ) : ℤ), by omega, fun t ht => ?_⟩
  let m := (t - x - 1).toNat
  have hm' : t = x + ((m + 1 : ℕ) : ℤ) := by dsimp [m]; omega
  rw [hm']
  exact hn m

/-- To the right of a contact, the maximum outward secant identifies the next face. -/
theorem next_contact_with_chord {z : ℤ → ℝ} (hz : CoercivePath z)
    (hnt : NoCollinearTriples z) {x : ℤ} (hx : SupportContact z univ x) :
    ∃ y, NextContact z x y ∧
      ∀ i, z i ≤ z x + ((i : ℝ) - x) * secant z x y := by
  obtain ⟨y, hy, hmax⟩ := has_max_right_secant hz x
  obtain ⟨_, s, hs⟩ := hx
  have hys : secant z x y ≤ s := by
    unfold secant
    rw [div_le_iff₀ (sub_pos.mpr (by exact_mod_cast hy)), mul_comm s]
    linarith only [hs y (mem_univ _)]
  have hline (i : ℤ) : z i ≤ z x + ((i : ℝ) - x) * secant z x y := by
    by_cases hi : x < i
    · have hm := hmax i hi
      unfold secant at hm
      have hp : (0 : ℝ) < (i : ℝ) - x := sub_pos.mpr (by exact_mod_cast hi)
      have hr := (div_le_iff₀ hp).mp (hmax i hi)
      rw [mul_comm] at hr
      linarith only [hr]
    · have hp : (i : ℝ) - x ≤ 0 := sub_nonpos.mpr (by exact_mod_cast le_of_not_gt hi)
      exact (hs i (mem_univ _)).trans (add_le_add le_rfl (mul_le_mul_of_nonpos_left hys hp))
  have hcy : SupportContact z univ y := by
    refine ⟨mem_univ _, secant z x y, fun i _ => ?_⟩
    have he := chord_right_eq z hy
    have hf : ((i : ℝ) - x) * secant z x y =
        ((i : ℝ) - y) * secant z x y + ((y : ℝ) - x) * secant z x y := by ring
    linarith only [hline i, he, hf]
  exact ⟨y, ⟨hy, ⟨mem_univ _, s, hs⟩, hcy,
    fun j hjx hjy => supportingChord_no_inner_contact hnt hjx hjy hline⟩, hline⟩

theorem nextContact_chord {z : ℤ → ℝ} (hz : CoercivePath z)
    (hnt : NoCollinearTriples z) {x y : ℤ} (h : NextContact z x y) :
    ∀ i, z i ≤ z x + ((i : ℝ) - x) * secant z x y := by
  obtain ⟨y', hy', hline⟩ := next_contact_with_chord hz hnt h.2.1
  rwa [nextContact_unique_right hy' h] at hline

/-- For the noncollinear coercive graph, the global support cylinders specify
exactly the gaps between consecutive hull contacts. -/
theorem hullWord_iff_faceWord {z : ℤ → ℝ} (hz : CoercivePath z) (hnt : NoCollinearTriples z)
    {c : ℕ → ℤ} (hc : StrictMono c) (k : ℕ) :
    HullWord z univ c k ↔ FaceWord z c k := by
  constructor
  · rintro ⟨hcontact, hchord⟩
    refine ⟨hcontact 0 (Nat.zero_le _), fun i hi => ⟨hc (Nat.lt_succ_self i),
      hcontact i hi.le, hcontact (i + 1) (by omega), ?_⟩⟩
    exact fun j hL hR => supportingChord_no_inner_contact hnt hL hR (fun x => hchord i hi x (mem_univ _))
  · rintro ⟨h0, hfaces⟩
    refine ⟨fun i hi => ?_, fun i hi j _ => nextContact_chord hz hnt (hfaces i hi) j⟩
    cases i with
    | zero => exact h0
    | succ i => exact (hfaces i (by omega)).2.2.1

theorem supportContact_reflect (z : ℤ → ℝ) (x : ℤ) :
    SupportContact (fun i => z (-i)) univ x ↔ SupportContact z univ (-x) := by
  constructor
  · rintro ⟨_, s, hs⟩
    refine ⟨mem_univ _, -s, fun j _ => ?_⟩
    have hh := hs (-j) (mem_univ _)
    simp only [neg_neg, Int.cast_neg] at hh ⊢
    have he : (-(j : ℝ) - (x : ℝ)) * s = ((j : ℝ) - -(x : ℝ)) * -s := by ring
    exact hh.trans_eq (congrArg (z (-x) + ·) he)
  · rintro ⟨_, s, hs⟩
    refine ⟨mem_univ _, -s, fun j _ => ?_⟩
    have hh := hs (-j) (mem_univ _)
    simp only [Int.cast_neg] at hh
    have he : (-(j : ℝ) - -(x : ℝ)) * s = ((j : ℝ) - (x : ℝ)) * -s := by ring
    exact hh.trans_eq (congrArg (z (-x) + ·) he)

theorem secant_reflect (z : ℤ → ℝ) (x y : ℤ) :
    secant (fun i => z (-i)) x y = -secant z (-x) (-y) := by
  unfold secant
  push_cast
  rw [show -(y : ℝ) - -(x : ℝ) = -((y : ℝ) - x) by ring, div_neg, neg_neg]

theorem prev_contact_exists {z : ℤ → ℝ} (hz : CoercivePath z) (hnt : NoCollinearTriples z)
    {x : ℤ} (hx : SupportContact z univ x) : ∃ y, NextContact z y x := by
  have hzc : CoercivePath (fun i => z (-i)) := by
    intro c s
    have hr := (hz (-c) s).1
    have hl := (hz (-c) s).2
    have he₁ (n : ℕ) : -(c + (n : ℤ)) = -c - (n : ℤ) := by omega
    have he₂ (n : ℕ) : -(c - (n : ℤ)) = -c + (n : ℤ) := by omega
    simpa only [he₁, he₂] using And.intro hl hr
  have hn : NoCollinearTriples (fun i => z (-i)) := by
    intro a b c ha hc h
    rw [secant_reflect, secant_reflect, neg_inj] at h
    exact hnt (-c) (-b) (-a) (by omega) (by omega) h.symm
  have hxc : SupportContact (fun i => z (-i)) univ (-x) :=
    (supportContact_reflect z (-x)).2 (by simpa using hx)
  obtain ⟨y, hy, _⟩ := next_contact_with_chord hzc hn hxc
  refine ⟨-y, by have := hy.1; omega, (supportContact_reflect z y).1 hy.2.2.1, hx, ?_⟩
  intro i hL hR hi
  exact hy.2.2.2 (-i) (by omega) (by omega)
    ((supportContact_reflect z (-i)).2 (by simpa using hi))

theorem contacts_unbounded {z : ℤ → ℝ} (hz : CoercivePath z) (hnt : NoCollinearTriples z) (a : ℤ) :
    (∃ x ≤ a, SupportContact z univ x) ∧ (∃ y > a, SupportContact z univ y) := by
  obtain ⟨x, hx⟩ := coercive_has_contact hz
  have hl (n : ℕ) : ∃ y ≤ x - (n : ℤ), SupportContact z univ y := by
    induction n with
    | zero => exact ⟨x, by omega, hx⟩
    | succ n ih =>
      obtain ⟨y, hy, hyc⟩ := ih
      obtain ⟨w, hw⟩ := prev_contact_exists hz hnt hyc
      exact ⟨w, by have := hw.1; omega, hw.2.1⟩
  have hr (n : ℕ) : ∃ y ≥ x + (n : ℤ), SupportContact z univ y := by
    induction n with
    | zero => exact ⟨x, by omega, hx⟩
    | succ n ih =>
      obtain ⟨y, hy, hyc⟩ := ih
      obtain ⟨w, hw, _⟩ := next_contact_with_chord hz hnt hyc
      exact ⟨w, by have := hw.1; omega, hw.2.2.1⟩
  obtain ⟨y, hy, hyc⟩ := hl (x - a).toNat
  obtain ⟨w, hw, hwc⟩ := hr (a - x + 1).toNat
  exact ⟨⟨y, by omega, hyc⟩, ⟨w, by omega, hwc⟩⟩

theorem measurableSet_nextContactEvent (δ : ℝ) (x y : ℤ) :
    MeasurableSet {E | NextContact (bilateralPath δ E) x y} := by
  by_cases hxy : x < y
  · simp only [NextContact, hxy, true_and, Set.ofPred_and, Set.ofPred_forall]
    refine (measurableSet_globalContactEvent δ x).inter
      ((measurableSet_globalContactEvent δ y).inter ?_)
    refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_
    exact (measurableSet_globalContactEvent δ j).compl
  · simp [NextContact, hxy]

theorem measurableSet_faceWordEvent (δ : ℝ) (c : ℕ → ℤ) (k : ℕ) :
    MeasurableSet {E | FaceWord (bilateralPath δ E) c k} := by
  simp only [FaceWord, Set.ofPred_and, Set.ofPred_forall]
  exact (measurableSet_globalContactEvent δ (c 0)).inter (MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun _ => measurableSet_nextContactEvent δ (c i) (c (i + 1)))

/-- Consecutive integer contacts bound an affine piece of the actual least
concave majorant on the real line. -/
theorem globalHull_face_eq {z : ℤ → ℝ} (hz : CoercivePath z) (hnt : NoCollinearTriples z)
    {a b : ℤ} (h : NextContact z a b) {x : ℝ} (hx : x ∈ Icc (a : ℝ) (b : ℝ)) :
    globalHull z x = z a + (x - (a : ℝ)) * secant z a b := by
  let m := secant z a b
  have hline := nextContact_chord hz hnt h
  have hmaj : (z a - m * (a : ℝ), m) ∈ affineMajorants z := by
    intro i
    change z i ≤ z a - m * (a : ℝ) + m * (i : ℝ)
    linarith only [hline i,
      show ((i : ℝ) - (a : ℝ)) * m = m * (i : ℝ) - m * (a : ℝ) by ring]
  have hne : (affineMajorants z).Nonempty := ⟨_, hmaj⟩
  apply le_antisymm
  · have hh := globalHull_le_affine hmaj x
    change globalHull z x ≤ z a - m * (a : ℝ) + m * x at hh
    linarith only [hh, show (x - (a : ℝ)) * m = m * x - m * (a : ℝ) by ring]
  · have hp : 0 < (b : ℝ) - (a : ℝ) := sub_pos.mpr (by exact_mod_cast h.1)
    let t := (x - (a : ℝ)) / ((b : ℝ) - (a : ℝ))
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hp.le
    have ht' : t ≤ 1 := (div_le_iff₀ hp).2 (by linarith [hx.2])
    have hrep : (1 - t) * (a : ℝ) + t * (b : ℝ) = x := by
      dsimp [t]
      field_simp
      ring
    have hconc := (globalHull_least hne).1.2 (mem_univ (a : ℝ)) (mem_univ (b : ℝ))
      (sub_nonneg.mpr ht') ht (sub_add_cancel 1 t)
    change (1 - t) * globalHull z a + t * globalHull z b ≤
      globalHull z ((1 - t) * (a : ℝ) + t * (b : ℝ)) at hconc
    rw [hrep, (globalHull_contact_iff hne a).1 h.2.1, (globalHull_contact_iff hne b).1 h.2.2.1] at hconc
    have he : z a + (x - (a : ℝ)) * m = (1 - t) * z a + t * z b := by
      dsimp [t, m]
      unfold secant
      ring
    rwa [he]

/-- Adjacent affine pieces have a strict slope drop, so they are distinct maximal faces. -/
theorem globalHull_face_slope_drop {z : ℤ → ℝ} (hnt : NoCollinearTriples z)
    {a b c : ℤ} (hab : NextContact z a b) (hbc : NextContact z b c) :
    secant z b c < secant z a b := by
  have h := (supportContact_iff_secants z univ b (mem_univ _)
    ⟨a, mem_univ _, hab.1⟩ ⟨c, mem_univ _, hbc.1⟩).1 hab.2.2.1
    a (mem_univ _) c (mem_univ _) hab.1 hbc.1
  have he : secant z b a = secant z a b := by
    unfold secant
    rw [← neg_sub (z a) (z b), ← neg_sub ((a : ℝ)) (b : ℝ), neg_div_neg_eq]
  rw [← he]
  exact lt_of_le_of_ne h (hnt a b c hab.1 hbc.1).symm

end BorelRenewal
