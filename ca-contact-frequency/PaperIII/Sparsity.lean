import PaperIII.CleanFaces
import PaperIII.SieveReduction

/-! Theorem 6 with the classical analytic inputs listed as ordinary premises. -/
open Filter CAFrequency
open scoped Topology
namespace PaperIII
noncomputable section

theorem ca_density_zero_of_margin_collapse {a : ℕ → ℕ} {z : ℕ → ℝ} {γ κ : ℝ}
    {k B : ℕ} {f : ℝ → ℝ} (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hB : ClassicalCAMaxMultiplicityBound B) (hsc : CAThresholdScales a z γ)
    (hpnt : PrimeRankAsymptotic) (hk : 0 < k) (hf : Regular f)
    (hc : Tendsto (curvature f) atTop (𝓝 κ))
    (hm : Tendsto (prefixMean (margin (abscissa f a) (caY k a))) atTop (𝓝 0))
    (hsieve : SelbergTupleUpperBound) (hmajor : TupleSingularSeriesMajorant)
    (hmean : TotientRatioPowerMean) :
    Tendsto (density (abscissa f a) (caY k a)) atTop (𝓝 0) :=
  ca_density_zero_of_margin_and_slab ha hz hB hsc hpnt hk hf hc hm
    (primeSlabAntiConcentration_of_selberg hpnt hsieve hmajor hmean)

/-- Critical contacts on the complete classical CA tail have relative density
zero, using the classical scales and upper-bound sieve. -/
theorem ca_critical_density_zero {a : ℕ → ℕ} {z : ℕ → ℝ} {γ : ℝ}
    {k B : ℕ} {f : ℝ → ℝ} (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hB : ClassicalCAMaxMultiplicityBound B) (hsc : CAThresholdScales a z γ)
    (hpnt : PrimeRankAsymptotic) (hk : 0 < k) (hf : Regular f)
    (hc : Tendsto (curvature f) atTop (𝓝 1)) (hsieve : SelbergTupleUpperBound)
    (hmajor : TupleSingularSeriesMajorant) (hmean : TotientRatioPowerMean) :
    Tendsto (density (abscissa f a) (caY k a)) atTop (𝓝 0) :=
  ca_density_zero_of_margin_collapse ha hz hB hsc hpnt hk hf hc
    (critical_margin_collapse ha hz hsc hk hf hc) hsieve hmajor hmean

end
end PaperIII
