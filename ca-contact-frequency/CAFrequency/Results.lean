module

public import CAFrequency.LocalBlocks
public import CAFrequency.Thresholds
public import CAHigherSparsity

@[expose] public section

open Filter FixedLevelFaithful

namespace CAFrequency

noncomputable section

/-- The inverse coordinate is characterized by a shared optimizing parameter
for the endpoints of each actual CA edge. -/
def SharedThresholdCoordinates (a : ℕ → ℕ) (z : ℕ → ℝ) : Prop :=
  Monotone z ∧ (∀ i, 1 < z i) ∧ ∀ i,
    GlobalCAMax (firstCritical (z i)) (a i) ∧
      GlobalCAMax (firstCritical (z i)) (a (i + 1))

/-- Sieve upper-tail input on the genuine normalized threshold gaps, at only
one level strictly above 1-α. -/
theorem ca_density_and_large_jumps_of_threshold_inputs {a c : ℕ → ℕ} {z : ℕ → ℝ}
    {k : ℕ} {α η : ℝ} (hk : 1 ≤ k) (hα : 0 < α) (hα' : α < 1)
    (ha : CATailEnumeration a) (hc : CAContactIndices k α a c)
    (hz : SharedThresholdCoordinates a z) (hη : 1 - α < η)
    (hrev : ThresholdReversalBound (caSlope k α a) z (1 - α))
    (hcrowd : CrowdedWindowsRare (thresholdGaps z) η)
    (hblocks : ∀ M, PositiveLowerFrequency (RisingPrimeCandidate k α a M)) :
    PositiveLowerFrequency (fun i => Contact k α (a i)) ∧
      ∀ M, PositiveLowerFrequency (fun j => M ≤ omega (a (c (j + 1)) / a (c j))) := by
  obtain ⟨β, hβ, hβη⟩ := exists_between hη
  have hη0 : 0 ≤ η := by linarith
  have hg := thresholdGaps_nonneg hz.1 hz.2.1
  have hr := longReversalsCrowded_of_threshold_bound hz.1 hz.2.1 hβ hrev
  have hd := windowDeficitsSmall_of_crowdedWindowsRare hg hη0 hcrowd
  exact ⟨ca_positive_contact_density_of_deficits hα ha hc hg hη0 hβη hr hd,
    fun M => ca_positive_large_jump_of_deficits hk hα hα' ha hc hg hη0 hβη hr hd (hblocks M)⟩

theorem ca_one_prime_zero_skip_of_threshold_inputs {a c : ℕ → ℕ} {z : ℕ → ℝ}
    {k : ℕ} {α η : ℝ} (hα : 0 < α) (hα' : α < 1)
    (ha : CATailEnumeration a) (hc : CAContactIndices k α a c)
    (hz : SharedThresholdCoordinates a z) (hη : 1 - α < η)
    (hrev : ThresholdReversalBound (caSlope k α a) z (1 - α))
    (hcrowd : CrowdedWindowsRare (thresholdGaps z) η)
    (hloc : ReversalEndpointsLocated (caSlope k α a))
    (hguard : UniformlyLocallyOrdered (caSlope k α a) (PrimeEdge k α a)) :
    PositiveLowerFrequency (fun j => faceLength c j = 1 ∧ Nat.Prime (a (c (j + 1)) / a (c j))) := by
  obtain ⟨β, hβ, hβη⟩ := exists_between hη
  have hη0 : 0 ≤ η := by linarith
  have hg := thresholdGaps_nonneg hz.1 hz.2.1
  have hr := longReversalsCrowded_of_threshold_bound hz.1 hz.2.1 hβ hrev
  have hd := windowDeficitsSmall_of_crowdedWindowsRare hg hη0 hcrowd
  exact ca_positive_prime_zero_skip_of_shielding hα ha hc hguard
    (remoteObstructionsSmall_of_windowDeficits hg hη0 hβη hr hloc hd)

end
end CAFrequency
