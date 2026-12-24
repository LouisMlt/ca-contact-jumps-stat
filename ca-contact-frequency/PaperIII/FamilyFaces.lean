import PaperIII.ArithmeticCofinality
import PaperIII.CompletedFaces
import PaperIII.RobinCofinality
import PaperIII.TieExclusion
import Mathlib.Data.Nat.Nth

open Filter CAFrequency FixedLevelFaithful
open scoped Topology
namespace PaperIII
noncomputable section

/-- A late tail of the family admits a complete increasing enumeration,
and the completed-face limits hold for each such enumeration. -/
def LateCompletedFaceLimits (a : ℕ → ℕ) (p : ℕ → Prop) : Prop :=
  ∃ N : ℕ, (∃ c : ℕ → ℕ, StrictMono c ∧ ∀ i, (N ≤ i ∧ p i) ↔ ∃ j, c j = i) ∧
    ∀ c : ℕ → ℕ, StrictMono c → (∀ i, (N ≤ i ∧ p i) ↔ ∃ j, c j = i) →
      (∀ j, a (c j) ∣ a (c (j+1))) ∧ CompletedFaceLimits a c

theorem completed_faces_of_cofinal_contacts {a : ℕ → ℕ} {z : ℕ → ℝ} {γ κ : ℝ}
    {k B : ℕ} {f : ℝ → ℝ} {p : ℕ → Prop} (ha : CATailEnumeration a)
    (hz : SharedThresholdCoordinates a z) (hB : ClassicalCAMaxMultiplicityBound B)
    (hsc : CAThresholdScales a z γ) (hk : 0 < k) (hf : Regular f) (hκ : 0 < κ)
    (hcurv : Tendsto (curvature f) atTop (𝓝 κ))
    (hp : ∀ i, p i → contact (abscissa f a) (caY k a) i)
    (hcof : ∀ N, ∃ i > N, p i) (hd : Tendsto (density (abscissa f a) (caY k a)) atTop (𝓝 0)) :
    LateCompletedFaceLimits a p := by
  obtain ⟨T,hT⟩ := ConcaveOn_ca_tail_of_curvature_pos hf hκ hcurv
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_contact_unique ha hz hk hT)
  let q (i : ℕ) := N ≤ i ∧ p i
  have hInf : (Set.ofPred q).Infinite := Set.infinite_of_not_bddAbove <| not_bddAbove_iff.mpr (fun n => by
    obtain ⟨i,hi,hpi⟩ := hcof (max n N)
    exact ⟨i,⟨(le_max_right ..).trans hi.le,hpi⟩,(le_max_left ..).trans_lt hi⟩)
  have hrepr (i : ℕ) : q i ↔ ∃ j, Nat.nth q j = i := by
    change i ∈ Set.ofPred q ↔ i ∈ Set.range (Nat.nth q)
    rw [Nat.range_nth_of_infinite hInf]
  refine ⟨N,⟨Nat.nth q,Nat.nth_strictMono hInf,hrepr⟩,fun c hc hcp => ?_⟩
  have hu (j : ℕ) : ∃ ε, UniqueCAMax ε (a (c j)) := by
    have h := (hcp (c j)).mpr ⟨j,rfl⟩
    exact hN _ h.1 (hp _ h.2)
  exact ⟨fun j => unique_ca_divisibility (hu j) (hu (j+1)) (ha.strictMono.monotone (hc (Nat.lt_succ_self j)).le),
    completed_face_divergence ha hz hB hsc hc hcp hu
      (density_zero_of_subset (fun i (h : q i) => hp i h.2) hd)⟩

theorem ca_arithmetic_families_completed_faces {a : ℕ → ℕ} {z : ℕ → ℝ} {γ b β η : ℝ} {k B : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hB : ClassicalCAMaxMultiplicityBound B) (hsc : CAThresholdScales a z γ)
    (hpnt : PrimeRankAsymptotic) (hk : 0 < k) (hb : 0 < b) (hβ : 0 < β) (hβ1 : β < 1)
    (hη : 1 < η) (hsieve : SelbergTupleUpperBound) (hmajor : TupleSingularSeriesMajorant)
    (hmean : TotientRatioPowerMean) :
    LateCompletedFaceLimits a (contact (abscissa (arithmeticPower b β) a) (caY k a)) ∧
    LateCompletedFaceLimits a (contact (abscissa (arithmeticLogPower b η) a) (caY k a)) := by
  obtain ⟨hc₁,hc₂⟩ := ca_arithmetic_families_cofinal ha hsc hk hb hβ hβ1 hη
  obtain ⟨hd₁,hd₂,_⟩ := ca_principal_families_sparse ha hz hB hsc hpnt hk hb hβ hβ1 hη hsieve hmajor hmean
  exact ⟨completed_faces_of_cofinal_contacts ha hz hB hsc hk (arithmeticPower_regular hb hβ)
    zero_lt_one (tendsto_curvature_arithmeticPower hb hβ hβ1) (fun _ h => h) hc₁ hd₁,
    completed_faces_of_cofinal_contacts ha hz hB hsc hk (arithmeticLogPower_regular hb (zero_lt_one.trans hη))
      zero_lt_one (tendsto_curvature_arithmeticLogPower hb hη) (fun _ h => h) hc₂ hd₂⟩

theorem ca_max_preserving_completed_faces {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ} {k B : ℕ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hB : ClassicalCAMaxMultiplicityBound B) (hsc : CAThresholdScales a z γ)
    (hpnt : PrimeRankAsymptotic) (hk : 0 < k) (hsieve : SelbergTupleUpperBound)
    (hmajor : TupleSingularSeriesMajorant) (hmean : TotientRatioPowerMean)
    (hRobin : StrictRobinOnTail a γ) (hdeficit : CARobinDeficitLimit a γ k) :
    LateCompletedFaceLimits a (maxPreservingContact (abscissa (robinPower k) a) (caY k a)) :=
  completed_faces_of_cofinal_contacts ha hz hB hsc hk (robinPower_regular hk) zero_lt_one
    (tendsto_curvature_robinPower hk) (fun _ => maxPreservingContact_contact)
    (ca_max_preserving_cofinal ha hk hRobin hdeficit)
    (ca_critical_density_zero ha hz hB hsc hpnt hk (robinPower_regular hk)
      (tendsto_curvature_robinPower hk) hsieve hmajor hmean)

end
end PaperIII
