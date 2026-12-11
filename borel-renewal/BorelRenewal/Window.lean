module

public import BorelRenewal.Stitch
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

open Set MeasureTheory

@[expose] public section

namespace BorelRenewal

/-- Padding of Q+1 elementary intervals at each end of the marked word. -/
def wordWindow (c : ℕ → ℤ) (k Q : ℕ) : Set ℤ :=
  Icc (c 0 - (Q : ℤ) - 1) (c k + (Q : ℤ) + 1)

noncomputable def exteriorOffset {Q : ℕ} (δ : ℝ) (u : Chart Q) : ℝ :=
  (Finset.univ : Finset (Fin (Q + 1))).sup' Finset.univ_nonempty
    (fun i => finitePath δ u (i.val + 1) / ((i.val + 1 : ℕ) : ℝ))

theorem exteriorOffset_nonneg {Q : ℕ} (δ : ℝ) (u : Chart Q) : 0 ≤ exteriorOffset δ u := by
  have h := Finset.le_sup' (s := (Finset.univ : Finset (Fin (Q + 1))))
    (fun i => finitePath δ u (i.val + 1) / ((i.val + 1 : ℕ) : ℝ))
    (Finset.mem_univ (0 : Fin (Q + 1)))
  change _ ≤ exteriorOffset δ u at h
  simpa [finitePath, finiteSlope] using h

@[fun_prop] theorem measurable_exteriorOffset {Q : ℕ} (δ : ℝ) :
    Measurable (exteriorOffset (Q := Q) δ) := by
  unfold exteriorOffset
  let f (i : Fin (Q + 1)) (u : Chart Q) :=
    finitePath δ u (i.val + 1) / ((i.val + 1 : ℕ) : ℝ)
  have hf : ∀ i, Measurable (f i) := fun i => (continuous_finitePath δ _).measurable.div_const _
  have he : (fun u : Chart Q =>
      (Finset.univ : Finset (Fin (Q + 1))).sup' Finset.univ_nonempty (fun i => f i u)) =
        (Finset.univ : Finset (Fin (Q + 1))).sup' Finset.univ_nonempty f :=
    funext fun u => (Finset.sup'_apply Finset.univ_nonempty f u).symm
  change Measurable (fun u : Chart Q => (Finset.univ : Finset (Fin (Q + 1))).sup'
    Finset.univ_nonempty (fun i => f i u))
  rw [he]
  exact Finset.measurable_sup' Finset.univ_nonempty (fun i _ => hf i)

theorem exteriorOffset_le_iff {Q : ℕ} (δ : ℝ) (u : Chart Q) (s : ℝ) :
    exteriorOffset δ u ≤ s ↔ ∀ t : ℕ, 0 < t → t ≤ Q + 1 → finitePath δ u t ≤ (t : ℝ) * s := by
  constructor
  · intro h t ht ht'
    let i : Fin (Q + 1) := ⟨t - 1, by omega⟩
    have hi : i.val + 1 = t := by dsimp [i]; omega
    have hh := Finset.le_sup' (s := (Finset.univ : Finset (Fin (Q + 1))))
      (fun i => finitePath δ u (i.val + 1) / ((i.val + 1 : ℕ) : ℝ)) (Finset.mem_univ i)
    change _ ≤ exteriorOffset δ u at hh
    rw [hi] at hh
    exact (div_le_iff₀ (by exact_mod_cast ht)).mp (hh.trans h) |>.trans_eq (mul_comm _ _)
  · intro h
    apply Finset.sup'_le
    intro i _
    exact (div_le_iff₀ (by positivity)).2 ((h (i.val + 1) (by omega) (by omega)).trans_eq (mul_comm _ _))

def leftChart (E : ExpSample) (c : ℤ) (Q : ℕ) : Chart Q :=
  fun i => leftIncrements E c i.val

def rightChart (E : ExpSample) (c : ℤ) (Q : ℕ) : Chart Q :=
  fun i => rightIncrements E c i.val

def markedCharts {k : ℕ} (n : Fin k → ℕ) (E : ExpSample) (c : ℕ → ℤ) : MarkedBlocks n :=
  fun i j => rightIncrements E (c i.val) j.val

def markedCuts (E : ExpSample) (c : ℕ → ℤ) (k : ℕ) : Chart (k + 1) :=
  fun i => E (c i.val + 1)

private theorem window_cuts {c : ℕ → ℤ} (hc : StrictMono c) {k Q i : ℕ}
    (hi : i ≤ k) : c i ∈ wordWindow c k Q := by
  have hl := hc.monotone (Nat.zero_le i)
  have hr := hc.monotone hi
  exact ⟨by omega, by omega⟩

private theorem window_interval {c : ℕ → ℤ} (hc : StrictMono c) {k Q i : ℕ}
    (hi : i < k) : Icc (c i) (c (i + 1)) ⊆ wordWindow c k Q :=
  Icc_subset_Icc (window_cuts hc hi.le).1 (window_cuts hc (Nat.succ_le_of_lt hi)).2

private theorem right_exterior {δ : ℝ} {E : ExpSample} {S Z : ℤ → ℝ}
    (h : BilateralIntegratedWalk δ E S Z) {c : ℕ → ℤ} (hc : StrictMono c)
    (k Q : ℕ) (s : ℝ) :
    (∀ x ∈ wordWindow c k Q, c k ≤ x →
      Z x ≤ Z (c k) + ((x : ℝ) - (c k : ℝ)) * s) ↔
      S (c k + 1) + exteriorOffset δ (rightChart E (c k) Q) ≤ s := by
  rw [← le_sub_iff_add_le', exteriorOffset_le_iff]
  have he (t : ℕ) (ht : t ≤ Q + 1) :
      Z (c k + t) ≤ Z (c k) + (((c k + (t : ℤ) : ℤ) : ℝ) - (c k : ℝ)) * s ↔
        finitePath δ (rightChart E (c k) Q) t ≤ (t : ℝ) * (s - S (c k + 1)) := by
    rw [(bilateral_right_geometry h (c k) t).2, (walk_restrict δ _ Q).2 t ht]
    unfold rightChart
    push_cast
    constructor <;> intro hh <;> linarith only [hh,
      show (t : ℝ) * (s - S (c k + 1)) = (t : ℝ) * s - (t : ℝ) * S (c k + 1) by ring]
  constructor
  · intro hh t _ hQ
    have hmem : c k + (t : ℤ) ∈ wordWindow c k Q := by
      have hp := (window_cuts hc (k := k) (Q := Q) (i := k) le_rfl).1
      exact ⟨by omega, by omega⟩
    exact (he t hQ).mp (hh _ hmem (by omega))
  · intro hh x hx hle
    let t := (x - c k).toNat
    have hrep : x = c k + (t : ℤ) := by dsimp [t]; omega
    have ht : t ≤ Q + 1 := by have := hx.2; omega
    rw [hrep]
    apply (he t ht).mpr
    by_cases hz : t = 0
    · simp [hz, finitePath]
    · exact hh t (by omega) ht

private theorem left_exterior {δ : ℝ} {E : ExpSample} {S Z : ℤ → ℝ}
    (h : BilateralIntegratedWalk δ E S Z) {c : ℕ → ℤ} (hc : StrictMono c)
    (k Q : ℕ) (s : ℝ) :
    (∀ x ∈ wordWindow c k Q, x ≤ c 0 →
      Z x ≤ Z (c 0) + ((x : ℝ) - (c 0 : ℝ)) * s) ↔
      s ≤ S (c 0) - exteriorOffset δ (leftChart E (c 0) Q) := by
  rw [le_sub_comm, exteriorOffset_le_iff]
  have he (t : ℕ) (ht : t ≤ Q + 1) :
      Z (c 0 - t) ≤ Z (c 0) + (((c 0 - (t : ℤ) : ℤ) : ℝ) - (c 0 : ℝ)) * s ↔
        finitePath δ (leftChart E (c 0) Q) t ≤ (t : ℝ) * (S (c 0) - s) := by
    rw [(bilateral_left_geometry h (c 0) t).2, (walk_restrict δ _ Q).2 t ht]
    unfold leftChart
    push_cast
    constructor <;> intro hh <;> linarith only [hh,
      show (t : ℝ) * (S (c 0) - s) = (t : ℝ) * S (c 0) - (t : ℝ) * s by ring]
  constructor
  · intro hh t _ hQ
    have hmem : c 0 - (t : ℤ) ∈ wordWindow c k Q := by
      have hp := (window_cuts hc (k := k) (Q := Q) (i := 0) (Nat.zero_le _)).2
      exact ⟨by omega, by omega⟩
    exact (he t hQ).mp (hh _ hmem (by omega))
  · intro hh x hx hle
    let t := (c 0 - x).toNat
    have hrep : x = c 0 - (t : ℤ) := by dsimp [t]; omega
    have ht : t ≤ Q + 1 := by have := hx.1; omega
    rw [hrep]
    apply (he t ht).mpr
    by_cases hz : t = 0
    · simp [hz, finitePath]
    · exact hh t (by omega) ht

private theorem intChord_formula {δ : ℝ} {E : ExpSample} {S Z : ℤ → ℝ}
    (h : BilateralIntegratedWalk δ E S Z) {c : ℕ → ℤ} {k : ℕ} (n : Fin k → ℕ)
    (hlen : ∀ i : Fin k, c (i.val + 1) = c i.val + (n i : ℤ) + 1) (i : Fin k) :
    intChordSlope Z c i.val = S (c i.val + 1) + meanSlope δ (markedCharts n E c i) ∧
      S (c (i.val + 1)) = S (c i.val + 1) + finiteSlope δ (markedCharts n E c i) (n i) := by
  have hright : c (i.val + 1) = c i.val + ((n i + 1 : ℕ) : ℤ) := by
    rw [hlen i]
    omega
  constructor
  · have hp := (bilateral_right_geometry h (c i.val) (n i + 1)).2
    rw [(walk_restrict δ _ (n i)).2 _ le_rfl] at hp
    rw [intChordSlope, secant, hright, hp]
    unfold meanSlope
    have hden : (((c i.val + ((n i + 1 : ℕ) : ℤ) : ℤ) : ℝ) - (c i.val : ℝ)) =
        ((n i + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hden]
    change (_ + _ + finitePath δ (markedCharts n E c i) _ - _) / _ = _
    field_simp
    ring
  · have hp := (bilateral_right_geometry h (c i.val) (n i)).1
    rw [(walk_restrict δ _ (n i)).1 _ le_rfl] at hp
    have he : c (i.val + 1) = c i.val + 1 + (n i : ℤ) := by rw [hlen i]; omega
    rw [he]
    exact hp

private theorem local_chord_iff {δ : ℝ} {E : ExpSample} {S Z : ℤ → ℝ}
    (h : BilateralIntegratedWalk δ E S Z) {c : ℕ → ℤ} {k : ℕ} (n : Fin k → ℕ)
    (hlen : ∀ i : Fin k, c (i.val + 1) = c i.val + (n i : ℤ) + 1) (i : Fin k) :
    chordDominates δ (markedCharts n E c i) ↔
      ∀ x ∈ Icc (c i.val) (c (i.val + 1)), Z x ≤ intChord Z c i.val x := by
  let u := markedCharts n E c i
  have hh (t : ℕ) (ht : t ≤ n i + 1) :
      Z (c i.val + t) ≤ intChord Z c i.val (c i.val + t) ↔
      finitePath δ u t ≤ (t : ℝ) * meanSlope δ u := by
    have hp := (bilateral_right_geometry h (c i.val) t).2
    rw [(walk_restrict δ _ (n i)).2 t ht] at hp
    change Z (c i.val + t) = Z (c i.val) + (t : ℝ) * S (c i.val + 1) + finitePath δ u t at hp
    rw [hp, intChord, (intChord_formula h n hlen i).1]
    change (_ ≤ Z (c i.val) + (((c i.val + (t : ℤ) : ℤ) : ℝ) - (c i.val : ℝ)) *
      (S (c i.val + 1) + meanSlope δ u)) ↔ _
    push_cast
    constructor <;> intro ht' <;> linarith only [ht',
      show ((c i.val : ℝ) + (t : ℝ) - (c i.val : ℝ)) *
        (S (c i.val + 1) + meanSlope δ u) =
        (t : ℝ) * S (c i.val + 1) + (t : ℝ) * meanSlope δ u by ring]
  constructor
  · intro hd x hx
    let t := (x - c i.val).toNat
    have he : x = c i.val + (t : ℤ) := by have := hx.1; dsimp [t]; omega
    have ht : t ≤ n i + 1 := by have := hx.2; rw [hlen i] at this; omega
    rw [he]
    apply (hh t ht).mpr
    by_cases h0 : t = 0
    · simp [h0, finitePath]
    by_cases h1 : t = n i + 1
    · rw [h1]
      unfold meanSlope
      field_simp
      exact le_rfl
    · let j : Fin (n i) := ⟨t - 1, by omega⟩
      have hj : j.val + 1 = t := by dsimp [j]; omega
      simpa only [hj] using hd j
  · intro hd j
    apply (hh (j.val + 1) (by omega)).mp
    apply hd
    rw [mem_Icc, hlen i]
    omega

private theorem stitchedSlopes_eq {δ : ℝ} {E : ExpSample} {S Z : ℤ → ℝ}
    (h : BilateralIntegratedWalk δ E S Z) {c : ℕ → ℤ} {k : ℕ} (n : Fin k → ℕ)
    (hlen : ∀ i : Fin k, c (i.val + 1) = c i.val + (n i : ℤ) + 1)
    (a b : ℝ) (j : Fin (k + 1)) :
    let L := S (c 0) - a
    let R := S (c k + 1) + b
    stitchedSlope Z c k L R j.val =
      S (c j.val) - Fin.cons (α := fun _ => ℝ) a
        (fun i => lastResidual δ (markedCharts n E c i)) j ∧
    stitchedSlope Z c k L R (j.val + 1) =
      S (c j.val + 1) - Fin.snoc (α := fun _ => ℝ)
        (fun i => firstResidual δ (markedCharts n E c i)) (-b) j := by
  dsimp only
  constructor
  · refine Fin.cases ?_ (fun i => ?_) j
    · simp [stitchedSlope]
    · rw [Fin.cons_succ]
      have hval : i.succ.val = i.val + 1 := rfl
      rw [hval, stitchedSlope, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel]
      rw [(intChord_formula h n hlen i).1, (intChord_formula h n hlen i).2]
      unfold lastResidual
      ring
  · refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [stitchedSlope]
    · rw [Fin.snoc_castSucc, Fin.val_castSucc, stitchedSlope, ite_eq_right (by omega),
        ite_eq_left (by omega), Nat.add_sub_cancel, (intChord_formula h n hlen i).1]
      simp [firstResidual, finiteSlope]

/-- The finite marked-word event is exactly the residual and boundary tests in the
independent increment coordinates. The outside hulls are left unspecified. -/
theorem window_hullWord_iff {δ : ℝ} {E : ExpSample} {S Z : ℤ → ℝ}
    (h : BilateralIntegratedWalk δ E S Z) (hE : ∀ i, 0 ≤ E i) {c : ℕ → ℤ}
    (hc : StrictMono c) {k : ℕ} (n : Fin k → ℕ)
    (hlen : ∀ i : Fin k, c (i.val + 1) = c i.val + (n i : ℤ) + 1) (Q : ℕ) :
    HullWord Z (wordWindow c k Q) c k ↔
      (markedCharts n E c, markedCuts E c k) ∈ markedEvent n δ
        (exteriorOffset δ (leftChart E (c 0) Q)) (exteriorOffset δ (rightChart E (c k) Q)) := by
  let a := exteriorOffset δ (leftChart E (c 0) Q)
  let b := exteriorOffset δ (rightChart E (c k) Q)
  let L := S (c 0) - a
  let R := S (c k + 1) + b
  have hthreshold (j : Fin (k + 1)) :
      stitchedSlope Z c k L R (j.val + 1) ≤ stitchedSlope Z c k L R j.val ↔
        markedThreshold δ a b (markedCharts n E c) j ≤ E (c j.val + 1) := by
    rw [(stitchedSlopes_eq h n hlen a b j).1, (stitchedSlopes_eq h n hlen a b j).2]
    have hs := (h.2.2 (c j.val + 1)).1
    have he : c j.val + 1 - 1 = c j.val := by omega
    rw [he] at hs
    unfold markedThreshold
    constructor <;> intro hh <;> linarith only [hh, hs]
  have hloc (i : Fin k) :
      markedCharts n E c i ∈ residualPolytope (n i) δ ↔
        ∀ x ∈ Icc (c i.val) (c (i.val + 1)), Z x ≤ intChord Z c i.val x := by
    rw [residualPolytope_iff_chordDominates, and_iff_right (show ∀ j, 0 ≤ markedCharts n E c i j from fun j => hE _), local_chord_iff h n hlen i]
  constructor
  · intro hw
    refine ⟨fun i => (hloc i).2 (fun x hx =>
      hw.2 i.val i.isLt x (window_interval hc i.isLt hx)), fun j => (hthreshold j).mp ?_⟩
    by_cases hk : k = 0
    · have hj : j.val = 0 := by omega
      obtain ⟨_, s, hs⟩ := hw.1 0 (Nat.zero_le _)
      have hleft := (left_exterior h hc k Q s).mp (fun x hx _ => hs x hx)
      have hright := (right_exterior h hc k Q s).mp (fun x hx _ => by simpa [hk] using hs x hx)
      simp only [hj, hk, stitchedSlope, Nat.reduceAdd, Nat.one_ne_zero, ite_false,
        ite_true]
      exact hright.trans hleft
    by_cases hj0 : j.val = 0
    · have hleft := (left_exterior h hc k Q (intChordSlope Z c 0)).mp
        (fun x hx _ => hw.2 0 (by omega) x hx)
      rw [hj0, stitchedSlope, stitchedSlope]
      simpa [show 1 ≤ k by omega] using hleft
    by_cases hjk : j.val = k
    · have hprev : j.val - 1 < k := by omega
      have hcidx : j.val - 1 + 1 = k := by omega
      have hn := intChord_right Z hc (j.val - 1)
      rw [hcidx] at hn
      have he (x : ℤ) : intChord Z c (j.val - 1) x =
          Z (c k) + ((x : ℝ) - (c k : ℝ)) * intChordSlope Z c (j.val - 1) := by
        unfold intChord at hn ⊢
        linear_combination hn
      have hr := (right_exterior h hc k Q (intChordSlope Z c (j.val - 1))).mp
        (fun x hx _ => (hw.2 _ hprev x hx).trans_eq (he x))
      rw [stitchedSlope, stitchedSlope, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right hj0, ite_eq_left (by omega)] 
      exact hr
    · have hj' : j.val < k := by omega
      have he : j.val - 1 + 1 = j.val := by omega
      have hprev := intChord_right Z hc (j.val - 1)
      rw [he] at hprev
      have hright := intChord_right Z hc j.val
      have hch := hw.2 (j.val - 1) (by omega) (c (j.val + 1)) (window_cuts hc (by omega))
      have hp : 0 < (c (j.val + 1) : ℝ) - (c j.val : ℝ) :=
        sub_pos.mpr (by exact_mod_cast hc (Nat.lt_succ_self j.val))
      have hrew (x : ℤ) : intChord Z c (j.val - 1) x =
          Z (c j.val) + ((x : ℝ) - (c j.val : ℝ)) * intChordSlope Z c (j.val - 1) := by
        unfold intChord at hprev ⊢
        linear_combination hprev
      rw [hrew, ← hright] at hch
      unfold intChord at hch
      have hmul : ((c (j.val + 1) : ℝ) - (c j.val : ℝ)) * intChordSlope Z c j.val ≤
          ((c (j.val + 1) : ℝ) - (c j.val : ℝ)) * intChordSlope Z c (j.val - 1) := by
        linarith only [hch]
      rw [stitchedSlope, stitchedSlope, ite_eq_right (by omega), ite_eq_left (by omega),
        ite_eq_right hj0, ite_eq_left (by omega), Nat.add_sub_cancel]
      exact le_of_mul_le_mul_left hmul hp
  · rintro ⟨hu, hb⟩
    apply stitch_sufficient (L := L) (R := R) hc (fun _ hi => window_cuts hc hi)
    · exact (left_exterior h hc k Q L).mpr le_rfl
    · exact (right_exterior h hc k Q R).mpr le_rfl
    · exact fun i hi => (hloc ⟨i, hi⟩).1 (hu ⟨i, hi⟩)
    · exact fun j hj => (hthreshold ⟨j, by omega⟩).mpr (hb ⟨j, by omega⟩)

end BorelRenewal
