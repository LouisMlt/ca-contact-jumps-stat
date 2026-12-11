module

public import BorelRenewal.LocalMargin
public import BorelRenewal.Faces
import Mathlib.MeasureTheory.Integral.Indicator

open Set Filter MeasureTheory
open scoped BigOperators ENNReal Topology

@[expose] public section

namespace BorelRenewal

def localContactEvent (δ : ℝ) (Q : ℕ) (x : ℤ) : Set ExpSample :=
  {E | 0 ≤ localSignedMargin δ Q x E}

theorem measurableSet_localContactEvent (δ : ℝ) (Q : ℕ) (x : ℤ) :
    MeasurableSet (localContactEvent δ Q x) :=
  measurableSet_le measurable_const (measurable_localSignedMargin δ Q x)

theorem mem_localContactEvent_iff_support (δ : ℝ) (Q : ℕ) (x : ℤ) (E : ExpSample) :
    E ∈ localContactEvent δ Q x ↔
      SupportContact (bilateralPath δ E) (Icc (x - (Q + 1 : ℕ)) (x + (Q + 1 : ℕ))) x := by
  let Z := bilateralPath δ E
  let D := Icc (x - ((Q + 1 : ℕ) : ℤ)) (x + ((Q + 1 : ℕ) : ℤ))
  change 0 ≤ localSignedMargin δ Q x E ↔ SupportContact Z D x
  have hx : x ∈ D := by dsimp [D]; constructor <;> omega
  have hL : x - 1 ∈ D := by dsimp [D]; constructor <;> omega
  have hR : x + 1 ∈ D := by dsimp [D]; constructor <;> omega
  rw [localSignedMargin_eq_secants, sub_nonneg, supportContact_iff_secants Z D x hx
    ⟨x - 1, hL, by omega⟩ ⟨x + 1, hR, by omega⟩]
  change localRightSecantSup Z Q x ≤ localLeftSecantInf Z Q x ↔ _
  constructor
  · intro h i hi j hj hil hjr
    let m : Fin (Q + 1) := ⟨(x - i).toNat - 1, by have := hi.1; omega⟩
    let n : Fin (Q + 1) := ⟨(j - x).toNat - 1, by have := hj.2; omega⟩
    have hm : x - ((m.val + 1 : ℕ) : ℤ) = i := by dsimp [m]; omega
    have hn : x + ((n.val + 1 : ℕ) : ℤ) = j := by dsimp [n]; omega
    rw [← hm, ← hn]
    exact (Finset.le_sup' _ (Finset.mem_univ n)).trans
      (h.trans (Finset.inf'_le _ (Finset.mem_univ m)))
  · intro h
    rw [localRightSecantSup, Finset.sup'_le_iff]
    intro n _
    rw [localLeftSecantInf, Finset.le_inf'_iff]
    intro m _
    exact h _ (by have := m.isLt; dsimp [D]; constructor <;> omega)
      _ (by have := n.isLt; dsimp [D]; constructor <;> omega) (by omega) (by omega)

/-- Positive and negative contact requirements at a fixed finite set of roots. -/
def contactPatternEvent (A : ℤ → Set ExpSample) (F : Finset ℤ) (p : ℤ → Bool) :
    Set ExpSample := {E | ∀ i ∈ F, E ∈ A i ↔ p i = true}

theorem measurableSet_contactPatternEvent {A : ℤ → Set ExpSample}
    (hA : ∀ i, MeasurableSet (A i)) (F : Finset ℤ) (p : ℤ → Bool) :
    MeasurableSet (contactPatternEvent A F p) := by
  rw [show contactPatternEvent A F p = ⋂ i ∈ F, if p i then A i else (A i)ᶜ by
    ext E
    simp only [contactPatternEvent, mem_ofPred_eq, mem_iInter]
    exact forall_congr' (fun i => forall_congr' (fun _ => by cases p i <;> simp))]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_
  split <;> first | exact hA i | exact (hA i).compl

theorem localPatternEvent_tendsto (δ : ℝ) (F : Finset ℤ) (p : ℤ → Bool) :
    Tendsto (fun Q => bilateralExp (contactPatternEvent (localContactEvent δ Q) F p)) atTop
      (𝓝 (bilateralExp (contactPatternEvent (globalContactEvent δ) F p))) := by
  classical
  apply tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure atTop bilateralExp
    (fun Q => measurableSet_contactPatternEvent (measurableSet_localContactEvent δ Q) F p)
  intro E
  let Z := bilateralPath δ E
  let r (i : ℤ) := Classical.choose (supportContact_eventually_stabilizes Z i)
  refine eventually_atTop.2 ⟨F.sup r, fun Q hQ => ?_⟩
  change (∀ i ∈ F, E ∈ localContactEvent δ Q i ↔ p i = true) ↔
    ∀ i ∈ F, E ∈ globalContactEvent δ i ↔ p i = true
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  have hr : r i ≤ Q + 1 := (Finset.le_sup (f := r) hi).trans (hQ.trans (Nat.le_succ Q))
  change _ ↔ (SupportContact Z univ i ↔ p i = true)
  rw [mem_localContactEvent_iff_support, Classical.choose_spec (supportContact_eventually_stabilizes Z i)
    (Q + 1) hr]

theorem global_facePattern_probability {k : ℕ} (n : Fin k → ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1) {c : ℕ → ℤ} (hc : StrictMono c)
    (hlen : ∀ i : Fin k, c (i.val + 1) = c i.val + (n i : ℤ) + 1) :
    bilateralExp {E | FaceWord (bilateralPath δ E) c k} =
      ENNReal.ofReal (1 - δ) * ∏ i, borelMass δ (n i) := by
  have he : {E | FaceWord (bilateralPath δ E) c k} =ᵐ[bilateralExp] globalHullWord δ c k := by
    filter_upwards [bilateralPath_ae_coercive hδ', bilateralPath_ae_noCollinear δ] with E hE hnt
    exact propext (hullWord_iff_faceWord hE hnt hc k).symm
  rw [measure_congr he, global_word_probability n hδ.le hc hlen 0, contact_probability_eq hδ hδ' 0]

end BorelRenewal
