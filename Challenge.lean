module

public import Mathlib

/-!
Full Paper II Challenge for the 72 principal Lean-checked theorem declarations.
External mathematical hypotheses are explicit arguments; `sorry` marks only the Challenge placeholders.
Global continuous marked laws left informal by the manuscript are outside this entry's scope.
Auxiliary-cache resets at five original module boundaries keep elaboration module-independent.
-/

noncomputable section
@[expose] public section

open Filter Topology Set MeasureTheory ProbabilityTheory Function
open scoped BigOperators ENNReal Topology Classical

namespace FixedLevelFaithful
/-- Sum of the positive divisors of n. -/
def sigma (n : ℕ) : ℕ := ArithmeticFunction.sigma 1 n
/-- The normalized divisor sum sigma(n)/n. -/
def rho (n : ℕ) : ℝ := (sigma n : ℝ) / (n : ℝ)
/-- The classical CA objective rho(n) * n^(-eps). -/
def caObjective (eps : ℝ) (n : ℕ) : ℝ := rho n * (n : ℝ) ^ (-eps)
/-- At positive eps, n is a global maximizer of the CA objective over all positive integers; ties are allowed. -/
def GlobalCAMax (eps : ℝ) (n : ℕ) : Prop :=
  0 < n ∧ 0 < eps ∧ ∀ m : ℕ, 0 < m → caObjective eps m ≤ caObjective eps n
/-- n is classically colossally abundant when it globally maximizes the CA objective at some positive eps. -/
def CA (n : ℕ) : Prop := ∃ eps : ℝ, GlobalCAMax eps n
/-- Classical CA competitors at or above the reference integer 55440. -/
def D (n : ℕ) : Prop := CA n ∧ 55440 ≤ n
/-- The horizontal coordinate (log n)^alpha. -/
def X (alpha : ℝ) (n : ℕ) : ℝ := (Real.log (n : ℝ)) ^ alpha
/-- The vertical coordinate rho(n)^k. -/
def Y (k : ℕ) (n : ℕ) : ℝ := rho n ^ k
/-- An allowed point admitting a global upper supporting line of nonnegative slope on the allowed set. -/
def GlobalContact (Allowed : ℕ → Prop) (x y : ℕ → ℝ) (n : ℕ) : Prop :=
  Allowed n ∧ ∃ lam : ℝ, 0 ≤ lam ∧
    ∀ m : ℕ, Allowed m → y m - lam * x m ≤ y n - lam * x n
/-- A global contact on the CA competitor set, excluding the reference integer 55440 from the reported contacts. -/
def Contact (k : ℕ) (alpha : ℝ) (n : ℕ) : Prop :=
  n ≠ 55440 ∧ GlobalContact D (X alpha) (Y k) n
/-- The number of distinct prime divisors of n. -/
def omega (n : ℕ) : ℕ := n.primeFactors.card
/-- The auxiliary factor (1 + 1/z)^k - 1 used in elementary slope estimates. -/
def A (k : ℕ) (z : ℝ) : ℝ := (1 + 1/z)^k - 1
/-- The sum p + p^2 + ... + p^a, with the empty sum equal to zero. -/
def primePowerSum (p a : ℕ) : ℝ := ∑ j ∈ Finset.range a, (p : ℝ)^(j+1)
/-- The critical parameter at which exponent a at prime p becomes optional in the classical CA maximization rule. -/
def criticalValue (p a : ℕ) : ℝ :=
  Real.log (1+1/primePowerSum p a) / Real.log (p : ℝ)
/-- The inverse critical-level coordinate log(1 + 1/x)/log(x). -/
def firstCritical (x : ℝ) : ℝ := Real.log (1+1/x)/Real.log x
/-- No higher-prime-power critical event has its level between the coordinates associated with v+H and v. -/
def CleanWindow (v H : ℕ) : Prop :=
  2 ≤ v ∧ ∀ q a : ℕ, Nat.Prime q → 2 ≤ a →
    ¬ (firstCritical ((v+H : ℕ) : ℝ) ≤ criticalValue q a ∧ criticalValue q a ≤ firstCritical v)
end FixedLevelFaithful
open FixedLevelFaithful
namespace BorelRenewal
/-- A finite real vector of length n used for exponential increments. -/
abbrev Chart (n : ℕ) := Fin n → ℝ
/-- Append the negative coordinate sum, producing a vector whose coordinates sum to zero. -/
def complete {n : ℕ} (u : Chart n) : Chart (n + 1) :=
  Fin.snoc u (-∑ i, u i)
/-- The discrete Green kernel min(t,h) * (m - max(t,h)) / m. -/
noncomputable def green (m t h : ℕ) : ℝ :=
  (min t h : ℝ) * ((m : ℝ) - (max t h : ℝ)) / m
/-- The Green-kernel residual of an increment vector from its closing chord, including the parabolic correction. -/
noncomputable def chordResidual {n : ℕ} (δ : ℝ) (u : Chart n) (t : ℕ) : ℝ :=
  (∑ h : Fin n, green (n + 1) t (h.val + 1) * u h) -
    δ / 2 * (t : ℝ) * ((n + 1 : ℕ) - (t : ℝ))
/-- Equation (3) in the original, noncentered increment coordinates. -/
def residualPolytope (n : ℕ) (δ : ℝ) : Set (Chart n) :=
  {u | (∀ i, 0 ≤ u i) ∧ ∀ t : Fin n, chordResidual δ u (t.val + 1) ≤ 0}
theorem volume_residualPolytope_cayley (m : ℕ) (hm : 2 ≤ m) {δ : ℝ} (hδ : 0 ≤ δ) :
    MeasureTheory.volume.real (residualPolytope (m - 1) δ) =
      (m : ℝ) ^ (m - 2) / ((m - 1).factorial : ℝ) * δ ^ (m - 1) := by sorry
/-- A point of the data lying on an affine majorant of all data in the domain. -/
def SupportContact (z : ℤ → ℝ) (domain : Set ℤ) (k : ℤ) : Prop :=
  k ∈ domain ∧ ∃ s : ℝ, ∀ j ∈ domain, z j ≤ z k + ((j : ℝ) - k) * s
/-- The slope of the secant between integer vertices k and j. -/
noncomputable def secant (z : ℤ → ℝ) (k j : ℤ) : ℝ :=
  (z j - z k) / ((j : ℝ) - k)
/-- The finite integrated-walk slope sequence, initialized to zero and incremented by delta minus the input gaps. -/
def finiteSlope {n : ℕ} (δ : ℝ) (u : Chart n) : ℕ → ℝ
  | 0 => 0
  | k + 1 => finiteSlope δ u k + δ - (if hk : k < n then u ⟨k, hk⟩ else 0)
/-- The finite integrated height obtained by cumulatively summing finiteSlope. -/
def finitePath {n : ℕ} (δ : ℝ) (u : Chart n) : ℕ → ℝ
  | 0 => 0
  | k + 1 => finitePath δ u k + finiteSlope δ u k
/-- The average slope over the n+1 steps of a finite integrated walk. -/
noncomputable def meanSlope {n : ℕ} (δ : ℝ) (u : Chart n) : ℝ :=
  finitePath δ u (n + 1) / (n + 1 : ℕ)
/-- The joint distribution of the independent internal Exp(1) increments. -/
noncomputable def iidExp (n : ℕ) : Measure (Chart n) := Measure.pi fun _ => expMeasure 1
/-- The finite product of unit exponential measures is a probability measure. -/
instance iidExp_isProbability (n : ℕ) : IsProbabilityMeasure (iidExp n) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  unfold iidExp
  infer_instance
/-- The initial elementary slope minus the mean slope of a finite block. -/
noncomputable def firstResidual {n : ℕ} (δ : ℝ) (u : Chart n) : ℝ :=
  finiteSlope δ u 0 - meanSlope δ u
/-- The final elementary slope minus the mean slope of a finite block. -/
noncomputable def lastResidual {n : ℕ} (δ : ℝ) (u : Chart n) : ℝ :=
  finiteSlope δ u n - meanSlope δ u
/-- A dependent family of increment charts, one for each block length. -/
abbrev Blocks {k : ℕ} (n : Fin (k + 1) → ℕ) := (b : Fin (k + 1)) → Chart (n b)
/-- The minimum boundary increment required for a strict fitted-slope drop between adjacent blocks. -/
noncomputable def boundaryShift {k : ℕ} {n : Fin (k + 1) → ℕ}
    (δ : ℝ) (u : Blocks n) (b : Fin k) : ℝ :=
  δ + lastResidual δ (u b.castSucc) - firstResidual δ (u b.succ)
/-- The product measure for independent internal block increments and boundary increments. -/
noncomputable def partitionInput {k : ℕ} (n : Fin (k + 1) → ℕ) :
    Measure (Blocks n × Chart k) :=
  (Measure.pi fun b => iidExp (n b)).prod (iidExp k)
/-- In input coordinates the hull constraints are the within-block chord tests and strictly positive drops between adjacent fitted slopes. -/
def partitionEvent {k : ℕ} (n : Fin (k + 1) → ℕ) (δ : ℝ) : Set (Blocks n × Chart k) :=
  {x | (∀ b, x.1 b ∈ residualPolytope (n b) δ) ∧ ∀ b, boundaryShift δ x.1 b < x.2 b}
/-- The positional first/last residual exposed at a block endpoint in the finite partition weight. -/
noncomputable def exposedResidual {k : ℕ} (b : Fin (k + 1)) {n : ℕ} (δ : ℝ)
    (u : Chart n) : ℝ :=
  (if b = Fin.last k then lastResidual δ u else 0) -
    (if b = 0 then firstResidual δ u else 0)
/-- Depending on the position of the block, this is A, B, J, or C. -/
noncomputable def blockWeight {k : ℕ} (b : Fin (k + 1)) (n : ℕ) (δ : ℝ) : ℝ≥0∞ :=
  ∫⁻ u in residualPolytope n δ, ENNReal.ofReal (Real.exp (exposedResidual b δ u))
theorem finite_partition_probability {k : ℕ} (n : Fin (k + 1) → ℕ)
    (δ : ℝ) (hδ : 0 ≤ δ) :
    partitionInput n (partitionEvent n δ) =
      ENNReal.ofReal (Real.exp (-((k : ℝ) + ∑ b, (n b : ℝ)) * δ)) *
        ∏ b, blockWeight b (n b) δ := by sorry
/-- A least concave majorant on the real interval spanned by the finite integer data. -/
def IsLeastConcaveMajorant (z : ℕ → ℝ) (N : ℕ) (f : ℝ → ℝ) : Prop :=
  ConcaveOn ℝ (Icc 0 (N : ℝ)) f ∧
    (∀ j ≤ N, z j ≤ f j) ∧
    ∀ g : ℝ → ℝ, ConcaveOn ℝ (Icc 0 (N : ℝ)) g →
      (∀ j ≤ N, z j ≤ g j) → ∀ x ∈ Icc 0 (N : ℝ), f x ≤ g x
/-- The slope between two consecutive cut vertices. -/
noncomputable def blockSlope (z : ℕ → ℝ) (cut : ℕ → ℕ) (i : ℕ) : ℝ :=
  (z (cut (i + 1)) - z (cut i)) / ((cut (i + 1) : ℝ) - cut i)
/-- The affine chord through the endpoints of one cut block. -/
noncomputable def blockChord (z : ℕ → ℝ) (cut : ℕ → ℕ) (i : ℕ) (x : ℝ) : ℝ :=
  z (cut i) + (x - cut i) * blockSlope z cut i
/-- The given endpoints delimit the maximal affine pieces of the finite upper hull. Consecutive slopes are strictly ordered, so each listed piece is maximal. -/
def HasSpecifiedFaces (z : ℕ → ℝ) (cut : ℕ → ℕ) (K : ℕ) : Prop :=
  ∃ f, IsLeastConcaveMajorant z (cut K) f ∧
    (∀ i < K, ∀ x ∈ Icc (cut i : ℝ) (cut (i + 1) : ℝ), f x = blockChord z cut i x) ∧
    ∀ i, i + 1 < K → blockSlope z cut (i + 1) < blockSlope z cut i
/-- In the bilateral model, the manuscript labels the slope to vertex i by i. -/
def BilateralIntegratedWalk (δ : ℝ) (E S Z : ℤ → ℝ) : Prop :=
  S 0 = 0 ∧ Z 0 = 0 ∧
    ∀ i, S i - S (i - 1) = δ - E i ∧ Z i - Z (i - 1) = S i
/-- Intercept-slope pairs for affine majorants of every integer datum. -/
def affineMajorants (z : ℤ → ℝ) : Set (ℝ × ℝ) :=
  {p | ∀ i : ℤ, z i ≤ p.1 + p.2 * (i : ℝ)}
/-- The pointwise infimum of all affine majorants of the integer data. -/
noncomputable def globalHull (z : ℤ → ℝ) (x : ℝ) : ℝ :=
  sInf ((fun p : ℝ × ℝ => p.1 + p.2 * x) '' affineMajorants z)
/-- A bilateral sequence of real exponential increments indexed by the integers. -/
abbrev ExpSample := ℤ → ℝ
/-- The product measure of independent unit exponential increments on the bilateral lattice. -/
noncomputable def bilateralExp : Measure ExpSample :=
  Measure.infinitePi fun _ => expMeasure 1
/-- The bilateral product of unit exponential measures is a probability measure. -/
instance : IsProbabilityMeasure bilateralExp := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  unfold bilateralExp
  infer_instance
/-- The elementary slope walk with its initial slope pinned to zero. -/
def walkSlope (δ : ℝ) (u : ℕ → ℝ) : ℕ → ℝ :=
  Nat.rec 0 (fun t ih => ih + δ - u t)
/-- The integrated height obtained by cumulatively summing walkSlope. -/
def walkPath (δ : ℝ) (u : ℕ → ℝ) : ℕ → ℝ :=
  Nat.rec 0 (fun t ih => ih + walkSlope δ u t)
/-- The left exterior increments E(c-t), indexed by distance t from the cut. -/
def leftIncrements (E : ExpSample) (c : ℤ) (t : ℕ) : ℝ := E (c - t)
/-- The right exterior increments E(c+2+t), excluding the two central cut coordinates. -/
def rightIncrements (E : ExpSample) (c : ℤ) (t : ℕ) : ℝ := E (c + 2 + t)
/-- The elementary slope sequence of the bilateral integrated walk, pinned to zero at the origin. -/
def bilateralSlope (δ : ℝ) (E : ExpSample) : ℤ → ℝ
  | .ofNat 0 => 0
  | .ofNat (t + 1) => δ - E 1 + walkSlope δ (rightIncrements E 0) t
  | .negSucc t => -walkSlope δ (leftIncrements E 0) (t + 1)
/-- The integrated height sequence of the bilateral walk, pinned to zero at the origin. -/
def bilateralPath (δ : ℝ) (E : ExpSample) : ℤ → ℝ
  | .ofNat t => (t : ℝ) * (δ - E 1) + walkPath δ (rightIncrements E 0) t
  | .negSucc t => walkPath δ (leftIncrements E 0) (t + 1)
theorem bilateral_integrated (δ : ℝ) (E : ExpSample) :
    BilateralIntegratedWalk δ E (bilateralSlope δ E) (bilateralPath δ E) := by sorry
/-- Interior face lengths are indexed by their number of internal increments. -/
noncomputable def borelMass (δ : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-δ * ((n + 1 : ℕ) : ℝ)) *
    (δ * ((n + 1 : ℕ) : ℝ)) ^ n / (n + 1).factorial)
/-- Independent increments inside the marked word and at its cuts. -/
abbrev MarkedBlocks {k : ℕ} (n : Fin k → ℕ) := (i : Fin k) → Chart (n i)
/-- The product measure for internal marked-block increments and the increments at their cuts. -/
noncomputable def markedInput {k : ℕ} (n : Fin k → ℕ) :
    Measure (MarkedBlocks n × Chart (k + 1)) :=
  (Measure.pi fun i => iidExp (n i)).prod (iidExp (k + 1))
/-- At a cut, the inward residuals from the left and from the right add to the minimum exponential increment. The exterior residuals are `a` and `-b`. -/
noncomputable def markedThreshold {k : ℕ} {n : Fin k → ℕ} (δ a b : ℝ)
    (u : MarkedBlocks n) (i : Fin (k + 1)) : ℝ :=
  δ + Fin.cons (α := fun _ => ℝ) a (fun j => lastResidual δ (u j)) i -
    Fin.snoc (α := fun _ => ℝ) (fun j => firstResidual δ (u j)) (-b) i
/-- The event that internal blocks satisfy their chord constraints and every cut increment exceeds its marked threshold. -/
def markedEvent {k : ℕ} (n : Fin k → ℕ) (δ a b : ℝ) :
    Set (MarkedBlocks n × Chart (k + 1)) :=
  {x | (∀ i, x.1 i ∈ residualPolytope (n i) δ) ∧
    ∀ i, markedThreshold δ a b x.1 i ≤ x.2 i}
theorem marked_probability {k : ℕ} (n : Fin k → ℕ) {δ a b : ℝ}
    (hδ : 0 ≤ δ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    markedInput n (markedEvent n δ a b) =
      ENNReal.ofReal (Real.exp (-(δ + a + b))) * ∏ i, borelMass δ (n i) := by sorry
/-- The slope of the chord between successive integer cuts. -/
noncomputable def intChordSlope (z : ℤ → ℝ) (c : ℕ → ℤ) (i : ℕ) : ℝ :=
  secant z (c i) (c (i + 1))
/-- The affine chord between two successive integer cuts, evaluated at an integer vertex. -/
noncomputable def intChord (z : ℤ → ℝ) (c : ℕ → ℤ) (i : ℕ) (x : ℤ) : ℝ :=
  z (c i) + ((x : ℝ) - (c i : ℝ)) * intChordSlope z c i
/-- The cuts are contacts and every marked chord is a global support on the given domain. -/
def HullWord (z : ℤ → ℝ) (D : Set ℤ) (c : ℕ → ℤ) (k : ℕ) : Prop :=
  (∀ i ≤ k, SupportContact z D (c i)) ∧
    ∀ i < k, ∀ x ∈ D, z x ≤ intChord z c i x
/-- Padding of Q+1 elementary intervals at each end of the marked word. -/
def wordWindow (c : ℕ → ℤ) (k Q : ℕ) : Set ℤ :=
  Icc (c 0 - (Q : ℤ) - 1) (c k + (Q : ℤ) + 1)
/-- The maximal normalized finite-path correction determining an exterior supporting secant. -/
noncomputable def exteriorOffset {Q : ℕ} (δ : ℝ) (u : Chart Q) : ℝ :=
  (Finset.univ : Finset (Fin (Q + 1))).sup' Finset.univ_nonempty
    (fun i => finitePath δ u (i.val + 1) / ((i.val + 1 : ℕ) : ℝ))
/-- The length-Q chart of increments to the left of a cut. -/
def leftChart (E : ExpSample) (c : ℤ) (Q : ℕ) : Chart Q :=
  fun i => leftIncrements E c i.val
/-- The length-Q chart of increments to the right of a cut. -/
def rightChart (E : ExpSample) (c : ℤ) (Q : ℕ) : Chart Q :=
  fun i => rightIncrements E c i.val
/-- The common exterior probability factor obtained by integrating the two padded exterior charts. -/
noncomputable def windowBase (δ : ℝ) (Q : ℕ) : ℝ≥0∞ :=
  ∫⁻ u : Chart Q × Chart Q, ENNReal.ofReal (Real.exp
    (-(δ + exteriorOffset δ u.1 + exteriorOffset δ u.2))) ∂(iidExp Q).prod (iidExp Q)
/-- The event that the marked cuts and chords form a global hull word on the padded window. -/
def windowHullWord (δ : ℝ) (c : ℕ → ℤ) (k Q : ℕ) : Set ExpSample :=
  {E | HullWord (bilateralPath δ E) (wordWindow c k Q) c k}
theorem windowWord_probability {k : ℕ} (n : Fin k → ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    {c : ℕ → ℤ} (hc : StrictMono c)
    (hlen : ∀ i : Fin k, c (i.val + 1) = c i.val + (n i : ℤ) + 1) (Q : ℕ) :
    bilateralExp (windowHullWord δ c k Q) = windowBase δ Q * ∏ i, borelMass δ (n i) := by sorry
/-- The event that the specified vertex is a global supporting contact of the bilateral path. -/
noncomputable def globalContactEvent (δ : ℝ) (x : ℤ) : Set ExpSample :=
  {E | SupportContact (bilateralPath δ E) univ x}
/-- The event that the specified cuts are contacts and their chords support the entire bilateral path. -/
def globalHullWord (δ : ℝ) (c : ℕ → ℤ) (k : ℕ) : Set ExpSample :=
  {E | HullWord (bilateralPath δ E) univ c k}
theorem global_word_probability {k : ℕ} (n : Fin k → ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    {c : ℕ → ℤ} (hc : StrictMono c)
    (hlen : ∀ i : Fin k, c (i.val + 1) = c i.val + (n i : ℤ) + 1) (x : ℤ) :
    bilateralExp (globalHullWord δ c k) =
      bilateralExp (globalContactEvent δ x) * ∏ i, borelMass δ (n i) := by sorry
/-- On both sides of every vertex, the graph goes to minus infinity after any affine tilt. -/
def CoercivePath (z : ℤ → ℝ) : Prop :=
  ∀ (c : ℤ) (s : ℝ),
    Tendsto (fun n : ℕ => z (c + n) - (n : ℝ) * s) atTop atBot ∧
    Tendsto (fun n : ℕ => z (c - n) - (n : ℝ) * s) atTop atBot
theorem bilateralPath_ae_coercive {δ : ℝ} (hδ : δ < 1) :
    ∀ᵐ E ∂bilateralExp, CoercivePath (bilateralPath δ E) := by sorry
/-- No three strictly ordered integer vertices have equal adjacent secant slopes. -/
def NoCollinearTriples (z : ℤ → ℝ) : Prop :=
  ∀ a b c : ℤ, a < b → b < c → secant z b a ≠ secant z b c
theorem bilateralPath_ae_noCollinear (δ : ℝ) :
    ∀ᵐ E ∂bilateralExp, NoCollinearTriples (bilateralPath δ E) := by sorry
/-- x and y are consecutive global contacts, with no supporting contact strictly between them. -/
def NextContact (z : ℤ → ℝ) (x y : ℤ) : Prop :=
  x < y ∧ SupportContact z univ x ∧ SupportContact z univ y ∧
    ∀ j, x < j → j < y → ¬ SupportContact z univ j
/-- A specified finite sequence of consecutive global contacts of the path. -/
def FaceWord (z : ℤ → ℝ) (c : ℕ → ℤ) (k : ℕ) : Prop :=
  SupportContact z univ (c 0) ∧ ∀ i < k, NextContact z (c i) (c (i + 1))
theorem contacts_unbounded {z : ℤ → ℝ} (hz : CoercivePath z) (hnt : NoCollinearTriples z) (a : ℤ) :
    (∃ x ≤ a, SupportContact z univ x) ∧ (∃ y > a, SupportContact z univ y) := by sorry
theorem globalHull_face_eq {z : ℤ → ℝ} (hz : CoercivePath z) (hnt : NoCollinearTriples z)
    {a b : ℤ} (h : NextContact z a b) {x : ℝ} (hx : x ∈ Icc (a : ℝ) (b : ℝ)) :
    globalHull z x = z a + (x - (a : ℝ)) * secant z a b := by sorry
theorem globalHull_face_slope_drop {z : ℤ → ℝ} (hnt : NoCollinearTriples z)
    {a b c : ℤ} (hab : NextContact z a b) (hbc : NextContact z b c) :
    secant z b c < secant z a b := by sorry
/-- The probability that the origin is a global contact. -/
noncomputable def contactIntensity (δ : ℝ) : ℝ≥0∞ :=
  bilateralExp (globalContactEvent δ 0)
/-- The normalized restriction of bilateralExp obtained by conditioning on a contact at x. -/
noncomputable def palmMeasure (δ : ℝ) (x : ℤ) : Measure ExpSample :=
  (bilateralExp (globalContactEvent δ x))⁻¹ • bilateralExp.restrict (globalContactEvent δ x)
/-- The event that the bilateral path realizes the specified finite face word. -/
def faceWordEvent (δ : ℝ) (c : ℕ → ℤ) (k : ℕ) : Set ExpSample :=
  {E | FaceWord (bilateralPath δ E) c k}
theorem borel_palm_renewal {k : ℕ} (n : Fin k → ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    {c : ℕ → ℤ} (hc : StrictMono c)
    (hlen : ∀ i : Fin k, c (i.val + 1) = c i.val + (n i : ℤ) + 1)
    (r : ℕ) (hr : r ≤ k) :
    palmMeasure δ (c r) (faceWordEvent δ c k) = ∏ i, borelMass δ (n i) := by sorry
/-- The event that the next contact after x is exactly x+n+1. -/
def gapEvent (δ : ℝ) (x : ℤ) (n : ℕ) : Set ExpSample :=
  {E | NextContact (bilateralPath δ E) x (x + (n : ℤ) + 1)}
theorem borelMass_normalized {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) :
    ∑' n, borelMass δ n = 1 := by sorry
theorem borelMass_mean {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∑' n, (n + 1 : ℕ) * borelMass δ n = ENNReal.ofReal (1 / (1 - δ)) := by sorry
theorem contactIntensity_eq {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    contactIntensity δ = ENNReal.ofReal (1 - δ) := by sorry
theorem contact_probability_eq {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (x : ℤ) :
    bilateralExp (globalContactEvent δ x) = ENNReal.ofReal (1 - δ) := by sorry
theorem zero_skip_palm_probability {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) (x : ℤ) :
    palmMeasure δ x (gapEvent δ x 0) = ENNReal.ofReal (Real.exp (-δ)) := by sorry
/-- The chosen next global contact after a, with a+1 as the degenerate fallback. -/
noncomputable def nextVertex (z : ℤ → ℝ) (a : ℤ) : ℤ := by
  classical
  exact if h : ∃ b, NextContact z a b then Classical.choose h else a + 1
/-- The chosen previous global contact before b, with b-1 as the degenerate fallback. -/
noncomputable def prevVertex (z : ℤ → ℝ) (b : ℤ) : ℤ := by
  classical
  exact if h : ∃ a, NextContact z a b then Classical.choose h else b - 1
/-- The forward iteration of nextVertex, starting at the marked contact a. -/
noncomputable def forwardContact (z : ℤ → ℝ) (a : ℤ) : ℕ → ℤ :=
  Nat.rec a (fun _ ih => nextVertex z ih)
/-- The backward iteration of prevVertex, starting at the marked contact a. -/
noncomputable def backwardContact (z : ℤ → ℝ) (a : ℤ) : ℕ → ℤ :=
  Nat.rec a (fun _ ih => prevVertex z ih)
/-- Contact indices increase from left to right, with the marked contact at index zero. -/
noncomputable def contactAt (z : ℤ → ℝ) (a : ℤ) (i : ℤ) : ℤ :=
  if 0 ≤ i then forwardContact z a i.toNat else backwardContact z a (-i).toNat
/-- Number of lattice vertices skipped by the face at index i. -/
noncomputable def skippedAt (δ : ℝ) (a : ℤ) (E : ExpSample) (i : ℤ) : ℕ :=
  (contactAt (bilateralPath δ E) a (i + 1) - contactAt (bilateralPath δ E) a i - 1).toNat
theorem palmMeasure_ae_consecutive {δ : ℝ} (hδ' : δ < 1) (a : ℤ) :
    ∀ᵐ E ∂palmMeasure δ a, ∀ i, NextContact (bilateralPath δ E)
      (contactAt (bilateralPath δ E) a i) (contactAt (bilateralPath δ E) a (i + 1)) := by sorry
/-- The Borel distribution on skipped-vertex counts, with length equal to the count plus one. -/
noncomputable def borelDistribution (δ : ℝ) : Measure ℕ :=
  Measure.count.withDensity (borelMass δ)
theorem palm_borel_product {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) (a : ℤ) :
    (palmMeasure δ a).map (skippedAt δ a) =
      Measure.infinitePi (fun _ : ℤ => borelDistribution δ) := by sorry
theorem palm_borel_iid {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) (a : ℤ) :
    iIndepFun (fun i E => skippedAt δ a E i) (palmMeasure δ a) := by sorry
theorem palm_borel_halves_independent {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) (a : ℤ) :
    IndepFun (fun E (i : ℕ) => skippedAt δ a E (-(i : ℤ) - 1))
      (fun E (i : ℕ) => skippedAt δ a E (i : ℤ)) (palmMeasure δ a) := by sorry
/-- The Borel skipped-count distribution pushed forward by Nat.succ to positive face lengths. -/
noncomputable def borelLengthDistribution (δ : ℝ) : Measure ℕ :=
  (borelDistribution δ).map Nat.succ
/-- The positive length of face i, equal to its skipped-vertex count plus one. -/
noncomputable def faceLengthAt (δ : ℝ) (a : ℤ) (E : ExpSample) (i : ℤ) : ℕ :=
  skippedAt δ a E i + 1
theorem borelLengthDistribution_singleton (δ : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    borelLengthDistribution δ {m} =
      ENNReal.ofReal (Real.exp (-δ * (m : ℝ)) * (δ * (m : ℝ)) ^ (m - 1) / m.factorial) := by sorry
theorem palm_borel_faceLength_product {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) (a : ℤ) :
    (palmMeasure δ a).map (faceLengthAt δ a) =
      Measure.infinitePi (fun _ : ℤ => borelLengthDistribution δ) := by sorry
theorem palm_skip_strongLaw {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) (a : ℤ)
    (g : ℕ → ℤ) (hg : Function.Injective g) (f : ℕ → ℝ)
    (hf : Integrable f (borelDistribution δ)) :
    ∀ᵐ E ∂palmMeasure δ a, Tendsto
      (fun n : ℕ => (∑ i ∈ Finset.range n, f (skippedAt δ a E (g i))) / (n : ℝ))
      atTop (𝓝 (∫ j, f j ∂borelDistribution δ)) := by sorry
/-- The real indicator that the skipped-vertex count j equals n. -/
noncomputable def skipIndicator (n j : ℕ) : ℝ := if j = n then 1 else 0
theorem palm_skip_frequency {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) (a : ℤ)
    (g : ℕ → ℤ) (hg : Function.Injective g) :
    ∀ᵐ E ∂palmMeasure δ a, ∀ n : ℕ, Tendsto
      (fun N : ℕ => (∑ i ∈ Finset.range N, skipIndicator n (skippedAt δ a E (g i))) / (N : ℝ))
      atTop (𝓝 (borelMass δ n).toReal) := by sorry
theorem palm_zero_skip_frequency {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1) (a : ℤ)
    (g : ℕ → ℤ) (hg : Function.Injective g) :
    ∀ᵐ E ∂palmMeasure δ a, Tendsto
      (fun N : ℕ => (∑ i ∈ Finset.range N, skipIndicator 0 (skippedAt δ a E (g i))) / (N : ℝ))
      atTop (𝓝 (Real.exp (-δ))) := by sorry
theorem palm_contact_growth {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (a : ℤ) :
    ∀ᵐ E ∂palmMeasure δ a, Tendsto
      (fun N : ℕ => ((contactAt (bilateralPath δ E) a (N : ℤ) - a : ℤ) : ℝ) / (N : ℝ))
      atTop (𝓝 (1 / (1 - δ))) := by sorry
theorem ae_zero_skip_frequency_at_contacts {δ : ℝ} (hδ : 0 ≤ δ) (hδ' : δ < 1)
    (g : ℕ → ℤ) (hg : Function.Injective g) :
    ∀ᵐ E ∂bilateralExp, ∀ a, E ∈ globalContactEvent δ a → Tendsto
      (fun N : ℕ => (∑ i ∈ Finset.range N, skipIndicator 0 (skippedAt δ a E (g i))) / (N : ℝ))
      atTop (𝓝 (Real.exp (-δ))) := by sorry
/-- Number of contacts in the integer interval [a,a+N]. -/
noncomputable def latticeContactCount (z : ℤ → ℝ) (a : ℤ) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range (N + 1)).filter (fun m : ℕ => SupportContact z univ (a + (m : ℤ)))).card
theorem ae_lattice_contact_density_at_contacts {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∀ᵐ E ∂bilateralExp, ∀ a, E ∈ globalContactEvent δ a → Tendsto
      (fun N : ℕ => (latticeContactCount (bilateralPath δ E) a N : ℝ) / ((N + 1 : ℕ) : ℝ))
      atTop (𝓝 (1 - δ)) := by sorry
theorem ae_lattice_contact_density {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) :
    ∀ᵐ E ∂bilateralExp, ∀ b : ℤ, Tendsto
      (fun N : ℕ => (latticeContactCount (bilateralPath δ E) b N : ℝ) / ((N + 1 : ℕ) : ℝ))
      atTop (𝓝 (1 - δ)) := by sorry
/-- The radius is `Q+1`. The lattice gap at `c+1` is excluded from both exterior secant corrections. -/
noncomputable def localSignedMargin (δ : ℝ) (Q : ℕ) (c : ℤ) (E : ExpSample) : ℝ :=
  E (c + 1) - (δ + exteriorOffset δ (leftChart E c Q) +
    exteriorOffset δ (rightChart E c Q))
/-- The positive part of the fixed-radius local signed margin. -/
noncomputable def localPositiveMargin (δ : ℝ) (Q : ℕ) (c : ℤ) (E : ExpSample) : ℝ :=
  max (localSignedMargin δ Q c E) 0
theorem localSignedMargin_tail {δ t : ℝ} (hδ : 0 ≤ δ) (ht : 0 ≤ t) (Q : ℕ) (x : ℤ) :
    bilateralExp {E | t ≤ localSignedMargin δ Q x E} =
      windowBase δ Q * ENNReal.ofReal (Real.exp (-t)) := by sorry
theorem localSignedMargin_strict_tail {δ t : ℝ} (hδ : 0 ≤ δ) (ht : 0 ≤ t) (Q : ℕ) (x : ℤ) :
    bilateralExp {E | t < localSignedMargin δ Q x E} =
      windowBase δ Q * ENNReal.ofReal (Real.exp (-t)) := by sorry
theorem localSignedMargin_positive_mean {δ : ℝ} (hδ : 0 ≤ δ) (Q : ℕ) (x : ℤ) :
    ∫⁻ E, ENNReal.ofReal (localPositiveMargin δ Q x E) ∂bilateralExp = windowBase δ Q := by sorry
theorem localPositiveMargin_mean_tendsto {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1) (x : ℤ) :
    Tendsto (fun Q => ∫⁻ E, ENNReal.ofReal (localPositiveMargin δ Q x E) ∂bilateralExp)
      atTop (𝓝 (ENNReal.ofReal (1 - δ))) := by sorry
/-- The minimum of the left secants restricted to radius Q+1. -/
noncomputable def localLeftSecantInf (Z : ℤ → ℝ) (Q : ℕ) (c : ℤ) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty (α := Fin (Q + 1)))
    (fun j => secant Z c (c - ((j.val + 1 : ℕ) : ℤ)))
/-- The maximum of the right secants restricted to radius Q+1. -/
noncomputable def localRightSecantSup (Z : ℤ → ℝ) (Q : ℕ) (c : ℤ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty (α := Fin (Q + 1)))
    (fun j => secant Z c (c + ((j.val + 1 : ℕ) : ℤ)))
/-- The event that the fixed-radius local signed margin is nonnegative. -/
def localContactEvent (δ : ℝ) (Q : ℕ) (x : ℤ) : Set ExpSample :=
  {E | 0 ≤ localSignedMargin δ Q x E}
/-- Positive and negative contact requirements at a fixed finite set of roots. -/
def contactPatternEvent (A : ℤ → Set ExpSample) (F : Finset ℤ) (p : ℤ → Bool) :
    Set ExpSample := {E | ∀ i ∈ F, E ∈ A i ↔ p i = true}
theorem localPatternEvent_tendsto (δ : ℝ) (F : Finset ℤ) (p : ℤ → Bool) :
    Tendsto (fun Q => bilateralExp (contactPatternEvent (localContactEvent δ Q) F p)) atTop
      (𝓝 (bilateralExp (contactPatternEvent (globalContactEvent δ) F p))) := by sorry
theorem global_facePattern_probability {k : ℕ} (n : Fin k → ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hδ' : δ < 1) {c : ℕ → ℤ} (hc : StrictMono c)
    (hlen : ∀ i : Fin k, c (i.val + 1) = c i.val + (n i : ℤ) + 1) :
    bilateralExp {E | FaceWord (bilateralPath δ E) c k} =
      ENNReal.ofReal (1 - δ) * ∏ i, borelMass δ (n i) := by sorry
/-- Embed a finite gap chart into a bilateral sample, assigning zero outside its consecutive interval. -/
def extendGapBlock (lo : ℤ) {r : ℕ} (g : Chart r) (j : ℤ) : ℝ :=
  if h : lo ≤ j ∧ j < lo + (r : ℤ) then
    g ⟨(j - lo).toNat, (Int.toNat_lt (sub_nonneg.mpr h.1)).2 (sub_lt_iff_lt_add'.2 h.2)⟩
  else 0
/-- Simultaneous fixed-radius signed margins read from one consecutive block of gaps. All roots share the same coordinates on overlapping windows. -/
noncomputable def gapBlockSignedMargins {ι : Type*} (δ : ℝ) (Q : ℕ) (lo : ℤ) (r : ℕ)
    (root : ι → ℤ) (g : Chart r) : ι → ℝ :=
  fun i => localSignedMargin δ Q (root i) (extendGapBlock lo g)
theorem finite_hull_probability {k : ℕ} (n : Fin (k + 1) → ℕ)
    (δ : ℝ) (hδ : 0 ≤ δ) (cut : ℕ → ℕ) (h0 : cut 0 = 0) (hmono : StrictMono cut)
    (hlen : ∀ b : Fin (k + 1), cut (b.val + 1) = cut b.val + n b + 1) :
    iidExp (cut (k + 1) - 1) {u | HasSpecifiedFaces (finitePath δ u) cut (k + 1)} =
      ENNReal.ofReal (Real.exp (-((cut (k + 1) - 1 : ℕ) : ℝ) * δ)) *
        ∏ b, blockWeight b (n b) δ := by sorry
/-- The Boolean indicator that vertex j is a global contact. -/
noncomputable def contactField (δ : ℝ) (E : ExpSample) (j : ℤ) : Bool := by
  classical
  exact decide (E ∈ globalContactEvent δ j)
theorem contactField_stationary (δ : ℝ) (a : ℤ) :
    bilateralExp.map (fun E j => contactField δ E (a + j)) =
      bilateralExp.map (contactField δ) := by sorry
end BorelRenewal
namespace CAFrequency
/-- The edge index is its left vertex index. -/
def secant (x y : ℕ → ℝ) (u v : ℕ) : ℝ :=
  (y v - y u) / (x v - x u)
/-- The slope of the elementary edge from vertex u to vertex u+1. -/
def edgeSlope (x y : ℕ → ℝ) (u : ℕ) : ℝ := secant x y u (u + 1)
/-- The sum of g over the half-open integer interval [u,v). -/
def intervalMass (g : ℕ → ℝ) (u v : ℕ) : ℝ := ∑ i ∈ Finset.Ico u v, g i
/-- The number of elementary transitions between consecutive contact indices. -/
def faceLength (c : ℕ → ℕ) (j : ℕ) : ℕ := c (j + 1) - c j
/-- Count in a fixed integer prefix. Indices start at zero. -/
def prefixCount (p : ℕ → Prop) (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range N).filter p).card
/-- A positive constant d eventually bounds the prefix count below by d*N. -/
def PositiveLowerFrequency (p : ℕ → Prop) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ᶠ N : ℕ in atTop, d * N ≤ (prefixCount p N : ℝ)
/-- The real-valued indicator of a predicate, equal to one when it holds and zero otherwise. -/
def indicator (p : ℕ → Prop) (i : ℕ) : ℝ := if p i then 1 else 0
/-- Weak local inequalities suffice, including equal slopes. -/
def LocalSlopeOrder (s : ℕ → ℝ) (Q i : ℕ) : Prop :=
  (∀ j < i, i < j + Q → s i ≤ s j) ∧ (∀ j > i, j < i + Q → s j ≤ s i)
/-- One uniform lower bound, for all fixed guard radii. -/
def UniformlyLocallyOrdered (s : ℕ → ℝ) (p : ℕ → Prop) : Prop :=
  ∃ d : ℝ, 0 < d ∧ ∀ Q : ℕ, ∀ᶠ N : ℕ in atTop,
    d * N ≤ (prefixCount (fun i => p i ∧ LocalSlopeOrder s Q i) N : ℝ)
/-- All CA maximizers at or above the reference, with all ties retained. -/
structure CATailEnumeration (a : ℕ → ℕ) : Prop where
  strictMono : StrictMono a
  reference : a 0 = 55440
  complete : ∀ n, D n ↔ ∃ i, a i = n
/-- Contact indices in the exact CA enumeration. -/
structure CAContactIndices (k : ℕ) (α : ℝ) (a c : ℕ → ℕ) : Prop where
  strictMono : StrictMono c
  complete : ∀ i, Contact k α (a i) ↔ ∃ j, c j = i
/-- The horizontal CA coordinate X(alpha) evaluated at a(i). -/
def caX (α : ℝ) (a : ℕ → ℕ) (i : ℕ) : ℝ := X α (a i)
/-- The vertical CA coordinate Y(k) evaluated at a(i). -/
def caY (k : ℕ) (a : ℕ → ℕ) (i : ℕ) : ℝ := Y k (a i)
/-- The elementary slope sequence of the CA coordinates caX and caY. -/
def caSlope (k : ℕ) (α : ℝ) (a : ℕ → ℕ) : ℕ → ℝ := edgeSlope (caX α a) (caY k a)
/-- A rising block with an explicit set of fresh prime factors at its far endpoint. Only the endpoint information is used for the jump bound. -/
def RisingPrimeCandidate (k : ℕ) (α : ℝ) (a : ℕ → ℕ) (M i : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧
    (∀ j, i ≤ j → j + 1 < i + m → caSlope k α a j < caSlope k α a (j + 1)) ∧
    ∃ S : Finset ℕ, M ≤ S.card ∧ ∀ p ∈ S, Nat.Prime p ∧ p ∣ a (i + m) ∧ ¬p ∣ a i
/-- A clean one-step prime move whose geometric slope is nonnegative. -/
def PrimeEdge (k : ℕ) (α : ℝ) (a : ℕ → ℕ) (i : ℕ) : Prop :=
  0 ≤ caSlope k α a i ∧ ∃ p : ℕ, Nat.Prime p ∧ ¬p ∣ a i ∧ a (i + 1) = a i * p
/-- The infimum of all secants from earlier vertices to vertex i. -/
def leftSecantInf (x y : ℕ → ℝ) (i : ℕ) : ℝ :=
  sInf ((fun j => secant x y j i) '' Iio i)
/-- The supremum of all secants from vertex i to later vertices. -/
def rightSecantSup (x y : ℕ → ℝ) (i : ℕ) : ℝ :=
  sSup (secant x y i '' Ioi i)
/-- The positive logarithmic support margin, with the vertex at index zero weighted by zero. Secants run over the whole half-line. -/
def supportingMargin (x y : ℕ → ℝ) (i : ℕ) : ℝ :=
  (i : ℝ) * max (Real.log (leftSecantInf x y i) - Real.log (rightSecantSup x y i)) 0
/-- An actual block of successive CA states with distinct increasing prime labels and a uniform logarithmic bound on all internal adjacent prime gaps. -/
def NarrowCleanBlock (a : ℕ → ℕ) (m P : ℕ) (width : ℝ) (i : ℕ) : Prop :=
  ∃ p : Fin m → ℕ, StrictMono p ∧ (∀ r, Nat.Prime (p r)) ∧ (∀ r, P ≤ p r) ∧ (∀ r, ¬p r ∣ a i) ∧
    (∀ r : Fin m, a (i + (r.val + 1)) = a (i + r.val) * p r) ∧
    ∀ (r t : Fin m), r.val + 1 = t.val →
      (p t : ℝ) - p r ≤ width * Real.log (p r : ℝ)
/-- Only the density of fixed-length windows below the gap threshold is used. -/
def CrowdedWindowsRare (g : ℕ → ℝ) (η : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ ell : ℕ, 0 < ell ∧ ∀ᶠ N : ℕ in atTop,
    (prefixCount (fun i => intervalMass g i (i + ell) < η * ell) N : ℝ) ≤ ε * N
/-- Only a bounded enlargement of a prefix is needed. Early earlier endpoints are excluded eventually, separately from the bound on later endpoints. -/
def ReversalEndpointsLocated (s : ℕ → ℝ) : Prop :=
  (∀ U : ℕ, ∀ᶠ i : ℕ in atTop, ∀ j < i, s j ≤ s i → U ≤ j) ∧
  (∃ A : ℕ, 0 < A ∧ ∀ᶠ i : ℕ in atTop, ∀ j > i, s i ≤ s j → j ≤ A * i)
/-- The normalized threshold-coordinate gap (z(i+1)-z(i))/log(z(i)). -/
def thresholdGaps (z : ℕ → ℝ) (i : ℕ) : ℝ := (z (i + 1) - z i) / Real.log (z i)
/-- Uniform coordinate estimate from the draft's sharp arithmetic reversal lemma. The two-sided endpoint-location hypothesis is separate. -/
def ThresholdReversalBound (s z : ℕ → ℝ) (δ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ u : ℕ in atTop, ∀ v > u, s u ≤ s v →
    (z v - z u) / Real.log (z u) ≤ (δ + ε) * ((v - u : ℕ) + 1)
/-- The inverse coordinate is characterized by a shared optimizing parameter for the endpoints of each actual CA edge. -/
def SharedThresholdCoordinates (a : ℕ → ℕ) (z : ℕ → ℝ) : Prop :=
  Monotone z ∧ (∀ i, 1 < z i) ∧ ∀ i,
    GlobalCAMax (firstCritical (z i)) (a i) ∧
      GlobalCAMax (firstCritical (z i)) (a (i + 1))
theorem ca_density_and_large_jumps_of_threshold_inputs {a c : ℕ → ℕ} {z : ℕ → ℝ}
    {k : ℕ} {α η : ℝ} (hk : 1 ≤ k) (hα : 0 < α) (hα' : α < 1)
    (ha : CATailEnumeration a) (hc : CAContactIndices k α a c)
    (hz : SharedThresholdCoordinates a z) (hη : 1 - α < η)
    (hrev : ThresholdReversalBound (caSlope k α a) z (1 - α))
    (hcrowd : CrowdedWindowsRare (thresholdGaps z) η)
    (hblocks : ∀ M, PositiveLowerFrequency (RisingPrimeCandidate k α a M)) :
    PositiveLowerFrequency (fun i => Contact k α (a i)) ∧
      ∀ M, PositiveLowerFrequency (fun j => M ≤ omega (a (c (j + 1)) / a (c j))) := by sorry
theorem ca_one_prime_zero_skip_of_threshold_inputs {a c : ℕ → ℕ} {z : ℕ → ℝ}
    {k : ℕ} {α η : ℝ} (hα : 0 < α) (hα' : α < 1)
    (ha : CATailEnumeration a) (hc : CAContactIndices k α a c)
    (hz : SharedThresholdCoordinates a z) (hη : 1 - α < η)
    (hrev : ThresholdReversalBound (caSlope k α a) z (1 - α))
    (hcrowd : CrowdedWindowsRare (thresholdGaps z) η)
    (hloc : ReversalEndpointsLocated (caSlope k α a))
    (hguard : UniformlyLocallyOrdered (caSlope k α a) (PrimeEdge k α a)) :
    PositiveLowerFrequency (fun j => faceLength c j = 1 ∧ Nat.Prime (a (c (j + 1)) / a (c j))) := by sorry
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env fun _ => {}
/-- Positive at every edge index and asymptotic to `log i`. -/
def caIndexLog (i : ℕ) : ℝ := Real.log ((i : ℝ) + 2)
/-- The classical input from counting critical levels and evaluating the classical Euler product. All three profiles refer to the full numerical CA enumeration. These statements precede the elementary slope calculation. -/
structure CAThresholdScales (a : ℕ → ℕ) (z : ℕ → ℝ) (γ : ℝ) : Prop where
  threshold : Tendsto (fun i => Real.log (z i) - (caIndexLog i + Real.log (caIndexLog i)))
    atTop (𝓝 0)
  abscissa : Tendsto (fun i => Real.log (Real.log (a i : ℝ)) -
    (caIndexLog i + Real.log (caIndexLog i))) atTop (𝓝 0)
  ordinate : Tendsto (fun i => Real.log (rho (a i)) - Real.log (caIndexLog i)) atTop (𝓝 γ)
theorem ca_supporting_margin_conservation_of_threshold_scales {a c : ℕ → ℕ} {z : ℕ → ℝ}
    {k : ℕ} {α γ : ℝ} (hk : 0 < k) (hα : 0 < α) (ha : CATailEnumeration a)
    (hc : CAContactIndices k α a c) (hz : SharedThresholdCoordinates a z)
    (h : CAThresholdScales a z γ) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ *
      ∑ i ∈ Finset.range N, supportingMargin (caX α a) (caY k a) (i + 1)) atTop (𝓝 α) := by sorry
/-- The arithmetic mean of the first N values, using zero-based indices. -/
def prefixMean (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, f i
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env fun _ => {}
/-- The zero-based j-th prime in increasing order. -/
def primeAt (j : ℕ) : ℕ := Nat.nth Nat.Prime j
/-- The gap from prime j to prime j+1 divided by log(prime j). -/
def normalizedPrimeGap (j : ℕ) : ℝ :=
  ((primeAt (j + 1) : ℝ) - primeAt j) / Real.log (primeAt j : ℝ)
/-- A block of r consecutive normalized prime gaps starting at prime index j. -/
def primeGapBlock (r j : ℕ) : Fin r → ℝ := fun h => normalizedPrimeGap (j + h.val)
/-- The empirical probability measure on the first `N+1` observations. -/
def empiricalProbability {Ω : Type*} [MeasurableSpace Ω] (a : ℕ → Ω) (N : ℕ) :
    ProbabilityMeasure Ω := by
  classical
  refine ⟨((N + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ i ∈ Finset.range (N + 1), Measure.dirac (a i), ⟨?_⟩⟩
  simp only [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply,
    Measure.dirac_apply_of_mem (mem_univ _),
    Finset.sum_const, Finset.card_range, nsmul_one]
  exact ENNReal.inv_mul_cancel
    (ne_of_gt (ENNReal.coe_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos N))))
    (ENNReal.natCast_ne_top _)
/-- The product of r independent unit exponential laws, regarded as a probability measure. -/
def exponentialGapProduct (r : ℕ) : ProbabilityMeasure (Fin r → ℝ) := by
  let : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure Real.zero_lt_one
  exact (Measure.pi (fun _ : Fin r => expMeasure 1)).toProbabilityMeasure
/-- PG is weak empirical convergence for every fixed positive block length of consecutive normalized prime gaps. -/
def PrimeGapProductHypothesis : Prop :=
  ∀ r : ℕ, 0 < r → Tendsto (empiricalProbability (primeGapBlock r)) atTop
    (𝓝 (exponentialGapProduct r))
/-- A numerical edge on which a prime enters the factorization for the first time. Edges retain their indices in the complete CA enumeration. -/
def FreshPrimeEdge (a : ℕ → ℕ) (i p : ℕ) : Prop :=
  Nat.Prime p ∧ ¬ p ∣ a i ∧ a (i + 1) = a i * p
/-- A clean edge is a first-prime transition at a simple critical level. Freshness alone can hold on two different edges of a tied level. -/
def SimpleFreshPrimeEdge (a : ℕ → ℕ) (i p : ℕ) : Prop :=
  FreshPrimeEdge a i p ∧ ∀ q b : ℕ, Nat.Prime q → 1 ≤ b →
    criticalValue q b = criticalValue p 1 → q = p ∧ b = 1
/-- The classical tie bound in its optimizer form. A level with at most two critical prime-exponent events has at most four maximizing integers. -/
def ClassicalCAMaxMultiplicityBound (B : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ A : Finset ℕ, (∀ n ∈ A, GlobalCAMax ε n) → A.card ≤ B
/-- The finite set of edges below N that are not simple fresh-prime transitions. -/
noncomputable def exceptionalCAEdges (a : ℕ → ℕ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range N).filter (fun i => ¬ ∃ p, SimpleFreshPrimeEdge a i p)
/-- A run of m consecutive simple fresh-prime edges starting at index i. -/
def SimplePrimeRun (a : ℕ → ℕ) (m i : ℕ) : Prop :=
  ∀ j < m, ∃ p, SimpleFreshPrimeEdge a (i + j) p
/-- The prime number theorem in prime-rank form. The rank starts at zero. -/
def PrimeRankAsymptotic : Prop :=
  Tendsto (fun j : ℕ => (j : ℝ) / ((primeAt j : ℝ) / Real.log (primeAt j : ℝ))) atTop (𝓝 1)
/-- A block of r consecutive normalized threshold gaps starting at index i. -/
def thresholdGapBlock (z : ℕ → ℝ) (r i : ℕ) : Fin r → ℝ :=
  fun j => thresholdGaps z (i + j.val)
/-- The infimum of left secants restricted to at most R+1 earlier vertices. -/
def localLeftSecantInf (x y : ℕ → ℝ) (R i : ℕ) : ℝ :=
  sInf ((fun j => secant x y j i) '' Ico (i - (R + 1)) i)
/-- The supremum of right secants restricted to at most R+1 later vertices. -/
def localRightSecantSup (x y : ℕ → ℝ) (R i : ℕ) : ℝ :=
  sSup (secant x y i '' Ioc i (i + R + 1))
/-- Restrict both sides to at most `R+1` vertices and use the same vertex weight as for the global supporting margin. -/
def localSignedSupportingMargin (x y : ℕ → ℝ) (R i : ℕ) : ℝ :=
  (i : ℝ) * (Real.log (localLeftSecantInf x y R i) - Real.log (localRightSecantSup x y R i))
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env fun _ => {}
/-- The number 2R+1 of gaps in the joint fixed-radius window. -/
def localGapCount (R : ℕ) : ℕ := 2 * R + 1
/-- Finite integrated-walk margin with unit widths, taken at the middle vertex of the window. The gaps are ordered from the first to last edge. -/
def unitWidthWindowMargin (δ : ℝ) (R : ℕ) (g : Fin (localGapCount R) → ℝ) : ℝ :=
  let A (j : ℕ) := ∑ d ∈ Finset.range j, (δ - if hd : d < localGapCount R then g ⟨d, hd⟩ else 0)
  Finset.univ.inf' (Finset.univ_nonempty (α := Fin (R + 1)))
    (fun j => (∑ d ∈ Finset.range (R + 1 - j.val), A (j.val + d)) / (R + 1 - j.val : ℕ)) -
  Finset.univ.sup' (Finset.univ_nonempty (α := Fin (R + 1)))
    (fun j => (∑ d ∈ Finset.range (j.val + 1), A (R + 1 + d)) / (j.val + 1 : ℕ))
theorem ca_clean_window_margin_uniform {a : ℕ → ℕ} {z : ℕ → ℝ} {γ α K : ℝ} {k : ℕ}
    (R : ℕ) (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hk : 0 < k) (hα : 0 < α) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, SimplePrimeRun a (2 * (R + 1)) i →
      (∀ j : Fin (localGapCount R), thresholdGapBlock z (localGapCount R) i j ≤ K) →
      |localSignedSupportingMargin (caX α a) (caY k a) R (i + (R + 1)) -
        unitWidthWindowMargin (1 - α) R (thresholdGapBlock z (localGapCount R) i)| ≤ ε := by sorry
/-- The closed interval of Mastrostefano's theorem, counting integer primes. -/
def primeLogWindow (width : ℝ) (n : ℕ) : Finset ℕ :=
  (Finset.Icc n (n + ⌊width * Real.log (n : ℝ)⌋₊)).filter Nat.Prime
/-- The precise qualitative use of Theorem 1.1 of Mastrostefano (2019). -/
def MastrostefanoInput : Prop :=
  ∀ m : ℕ, ∃ width₀ : ℝ, 0 < width₀ ∧ ∀ width : ℝ, 0 < width → width < width₀ →
    PositiveLowerFrequency (fun n => (primeLogWindow width n).card = m)
/-- A finite counting interface for passing from integer starts to CA anchors. The map need only be correct on the eligible starts in the chosen prefix. -/
def WindowAnchorCounting (p q : ℕ → Prop) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X₀ : ℕ, ∀ᶠ N : ℕ in atTop, ∃ X B : ℕ,
    X₀ ≤ X ∧ 0 < X ∧ 0 < B ∧ (B : ℝ) * N ≤ C * X ∧ ∃ f : ℕ → ℕ,
      (∀ n < X, p n → f n < N ∧ q (f n)) ∧
      ∀ i : ℕ, (prefixCount (fun n => p n ∧ f n = i) X : ℝ) ≤ B
/-- Account for clean integer starts by assigning them to actual CA blocks. -/
def CleanWindowAccounting (a : ℕ → ℕ) (m P : ℕ) (width : ℝ) : Prop :=
  ∃ P₀ : ℕ, WindowAnchorCounting (fun n => (primeLogWindow width n).card = m ∧
    max P P₀ ≤ n ∧ CleanWindow n ⌊width * Real.log (n : ℝ)⌋₊)
    (NarrowCleanBlock a m P width)
theorem ca_density_and_large_jumps_of_prime_window_inputs {a c : ℕ → ℕ} {z : ℕ → ℝ}
    {k : ℕ} {α η : ℝ} (hk : 1 ≤ k) (hα : 0 < α) (hα' : α < 1)
    (ha : CATailEnumeration a) (hc : CAContactIndices k α a c)
    (hz : SharedThresholdCoordinates a z) (hη : 1 - α < η)
    (hrev : ThresholdReversalBound (caSlope k α a) z (1 - α))
    (hcrowd : CrowdedWindowsRare (thresholdGaps z) η)
    (hprimeWindows : MastrostefanoInput)
    (haccount : ∀ m : ℕ, 0 < m → ∀ P : ℕ, ∀ width : ℝ, 0 < width →
      CleanWindowAccounting a m P width) :
    PositiveLowerFrequency (fun i => FixedLevelFaithful.Contact k α (a i)) ∧
      ∀ M, PositiveLowerFrequency (fun j => M ≤ FixedLevelFaithful.omega (a (c (j + 1)) / a (c j))) := by sorry
theorem ca_positive_local_margin_eventually_dominated {a : ℕ → ℕ} {z : ℕ → ℝ} {γ α ε : ℝ}
    {k : ℕ} (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hk : 0 < k) (hα : 0 < α) (hα' : α ≤ 1) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ R,
      max (localSignedSupportingMargin (caX α a) (caY k a) R (i + 1)) 0 ≤
        (1 + ε) * thresholdGaps z i := by sorry
theorem ca_contact_density_upper_strict {a : ℕ → ℕ} {z : ℕ → ℝ}
    {k : ℕ} {α γ : ℝ} (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hk : 1 ≤ k) (hα : 0 < α) (hα' : α < 1)
    (hmastro : MastrostefanoInput) :
    ∃ d : ℝ, 0 < d ∧ limsup (prefixMean (indicator (fun i => Contact k α (a (i + 1))))) atTop ≤ 1 - d := by sorry
theorem ca_faces_eventual_relative_width {a c : ℕ → ℕ} {z : ℕ → ℝ} {k : ℕ} {α γ ε : ℝ}
    (ha : CATailEnumeration a) (hc : CAContactIndices k α a c) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hk : 0 < k) (hα : 0 < α) (hε : 0 < ε) :
    ∀ᶠ j in atTop, (c (j + 1) : ℝ) ≤ (1 + ε) * (c j : ℝ) := by sorry
/-- Mass of completed faces with at least M distinct prime factors in the jump. -/
def completedLargeJumpMass (a c : ℕ → ℕ) (M N : ℕ) : ℝ :=
  ∑ j ∈ (Finset.range N).filter (fun j => c (j + 1) ≤ N),
    if M ≤ omega (a (c (j + 1)) / a (c j)) then (faceLength c j : ℝ) else 0
theorem ca_transition_weighted_large_jumps {a c : ℕ → ℕ} {z : ℕ → ℝ}
    {k M : ℕ} {α γ : ℝ} (ha : CATailEnumeration a) (hc : CAContactIndices k α a c)
    (hz : SharedThresholdCoordinates a z) (hsc : CAThresholdScales a z γ)
    (hk : 1 ≤ k) (hα : 0 < α) (hα' : α < 1) (hM : 0 < M) (hmastro : MastrostefanoInput) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ N : ℕ in atTop, d * (N : ℝ) ≤ completedLargeJumpMass a c M N := by sorry
/-- Prescribed contact truth values at every offset in the finite set F. -/
def contactPattern (F : Finset ℕ) (bits : ℕ → Bool) (p : ℕ → Prop) (i : ℕ) : Prop :=
  ∀ j ∈ F, p (i + j) ↔ bits j = true
/-- The difference between successive contact indices. -/
def caContactSpacing (c : ℕ → ℕ) (j : ℕ) : ℕ := c (j + 1) - c j
/-- The number of distinct prime factors of the quotient between successive contact values. -/
def caPrimeJumpSize (a c : ℕ → ℕ) (j : ℕ) : ℕ := omega (a (c (j + 1)) / a (c j))
/-- The number of exceptional CA edges contained in face j. -/
def caFaceExceptionalCount (a c : ℕ → ℕ) (j : ℕ) : ℕ :=
  ((exceptionalCAEdges a (c (j + 1))).filter (c j ≤ ·)).card
theorem ca_face_discrepancy {a c : ℕ → ℕ} {z : ℕ → ℝ} {k : ℕ} {α : ℝ}
    (ha : CATailEnumeration a) (hc : CAContactIndices k α a c) (hz : SharedThresholdCoordinates a z)
    (hk : 0 < k) (hα : 0 < α) (hα' : α < 1) (j : ℕ) :
    caPrimeJumpSize a c j ≤ caContactSpacing c j ∧
      caContactSpacing c j - caPrimeJumpSize a c j ≤ caFaceExceptionalCount a c j := by sorry
theorem ca_discrepancy_mean_zero {a c : ℕ → ℕ} {z : ℕ → ℝ} {k B : ℕ} {α γ : ℝ}
    (ha : CATailEnumeration a) (hc : CAContactIndices k α a c) (hz : SharedThresholdCoordinates a z)
    (hB : ClassicalCAMaxMultiplicityBound B) (hsc : CAThresholdScales a z γ)
    (hk : 0 < k) (hα : 0 < α) (hα' : α < 1)
    (hD : Tendsto (prefixMean (indicator (fun i => Contact k α (a (i + 1))))) atTop (𝓝 α)) :
    Tendsto (prefixMean (fun j => ((caContactSpacing c j - caPrimeJumpSize a c j : ℕ) : ℝ))) atTop
      (𝓝 0) := by sorry
theorem ca_log_width_le_log_threshold {a : ℕ → ℕ} {z : ℕ → ℝ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z) (i : ℕ) :
    Real.log (a (i + 1) : ℝ) - Real.log (a i : ℝ) ≤ Real.log (z i) := by sorry
theorem ca_threshold_reversal_bound {a : ℕ → ℕ} {z : ℕ → ℝ} {k : ℕ} {α γ : ℝ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hk : 0 < k) (hα : 0 < α) (hα' : α < 1) :
    ThresholdReversalBound (caSlope k α a) z (1 - α) := by sorry
theorem ca_reversal_endpoints_located {a : ℕ → ℕ} {z : ℕ → ℝ} {k : ℕ} {α γ : ℝ}
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hsc : CAThresholdScales a z γ) (hk : 0 < k) (hα : 0 < α) :
    ReversalEndpointsLocated (caSlope k α a) := by sorry
/-- Moving prime count in (n, n + t log X] for the dyadic averaging block. -/
def shiftedPrimeCount (t : ℝ) (X n : ℕ) : ℝ :=
  ((Finset.Ioc n (n + ⌊t * Real.log (X : ℝ)⌋₊)).filter Nat.Prime).card
/-- The average over integer starts X < n <= 2X, normalized by X. -/
def dyadicMean (f : ℕ → ℝ) (X : ℕ) : ℝ :=
  (∑ n ∈ Finset.Ioc X (2 * X), f n) / X
/-- The projection of the draft's (M0) used here. The majorant is supplied at each fixed positive width; the constants are common to all widths. -/
def UnweightedMajorantMoment (c K : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ M : ℕ → ℕ → ℝ,
    (∀ᶠ X : ℕ in atTop, ∀ n ∈ Finset.Ioc X (2 * X), shiftedPrimeCount t X n ≤ M X n) ∧
    Tendsto (fun X : ℕ => dyadicMean (fun n => (M X n - c * t) ^ 2) X) atTop (𝓝 (K * t))
/-- Primes p for which p+h is also prime and both p and p+h are at most X. -/
def primePairBases (X h : ℕ) : Finset ℕ :=
  (Finset.range (X + 1)).filter (fun p => p.Prime ∧ (p + h).Prime ∧ p + h ≤ X)
/-- The sum of log(p)log(p+h) over the admissible prime-pair bases. -/
def weightedPrimePairs (X h : ℕ) : ℝ :=
  ∑ p ∈ primePairBases X h, Real.log (p : ℝ) * Real.log (p + h : ℕ)
/-- The finite set of primes at most X. -/
def primesAtMost (X : ℕ) : Finset ℕ := (Finset.range (X + 1)).filter Nat.Prime
/-- The prime number theorem in the form pi(X)log(X)/X tends to one. -/
def PrimeCountingAsymptotic : Prop :=
  Tendsto (fun X : ℕ => ((primesAtMost X).card : ℝ) * Real.log (X : ℝ) / X) atTop (𝓝 1)
/-- The fourth-moment projection of the unweighted divisor-sum sieve. A single pair of constants works at every fixed positive logarithmic width. -/
def FourthMomentSieve : Prop :=
  ∀ c₀ : ℝ, 4 < c₀ → ∃ c K : ℝ, 0 < c ∧ c < c₀ ∧ 0 ≤ K ∧ UnweightedMajorantMoment c K
theorem ca_density_and_large_jumps_of_unweighted_majorant {a c : ℕ → ℕ} {z : ℕ → ℝ}
    {k B : ℕ} {γ α C K : ℝ} (ha : CATailEnumeration a) (hc : CAContactIndices k α a c)
    (hz : SharedThresholdCoordinates a z) (hsc : CAThresholdScales a z γ) (hB : ClassicalCAMaxMultiplicityBound B)
    (hPNT : PrimeCountingAsymptotic) (hk : 1 ≤ k) (hα : 0 < α) (hα' : α < 1)
    (hC : 0 < C) (hCα : C * (1 - α) < 1) (hK : 0 ≤ K) (hm : UnweightedMajorantMoment C K)
    (hwin : MastrostefanoInput) :
    PositiveLowerFrequency (fun i => Contact k α (a i)) ∧
      ∀ M, PositiveLowerFrequency (fun j => M ≤ omega (a (c (j + 1)) / a (c j))) := by sorry
theorem ca_density_and_large_jumps_above_three_quarters_of_fourthMomentSieve
    {a c : ℕ → ℕ} {z : ℕ → ℝ} {k B : ℕ} {α γ : ℝ}
    (ha : CATailEnumeration a) (hc : CAContactIndices k α a c)
    (hz : SharedThresholdCoordinates a z) (hsc : CAThresholdScales a z γ)
    (hB : ClassicalCAMaxMultiplicityBound B) (hPNT : PrimeCountingAsymptotic)
    (hk : 1 ≤ k) (hα : 3 / 4 < α) (hα' : α < 1)
    (hfourth : FourthMomentSieve) (hwin : MastrostefanoInput) :
    PositiveLowerFrequency (fun i => Contact k α (a i)) ∧
      ∀ M, PositiveLowerFrequency (fun j => M ≤ omega (a (c (j + 1)) / a (c j))) := by sorry
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env fun _ => {}
/-- Distances from an integer start in the two orientations. -/
def primeOffset (right : Bool) (n p : ℕ) : ℝ :=
  if right then (p : ℝ) - n else (n : ℝ) - p
/-- In both orientations the near endpoint is open and the far endpoint is closed. -/
def exteriorPrimes (right : Bool) (u v : ℝ) (X n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (n + ⌈v * Real.log (X : ℝ)⌉₊ + 1)).filter (fun p =>
    p.Prime ∧ u * Real.log (X : ℝ) < primeOffset right n p ∧
      primeOffset right n p ≤ v * Real.log (X : ℝ))
/-- The primes within distance H*log(X) of the integer start n. -/
def guardPrimes (H : ℝ) (X n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (n + ⌈H * Real.log (X : ℝ)⌉₊ + 1)).filter (fun p =>
    p.Prime ∧ |(p : ℝ) - n| ≤ H * Real.log (X : ℝ))
/-- The primes in the right-oriented centre interval (0,w*log(X)] around n. -/
def centrePrimes (w : ℝ) (X n : ℕ) : Finset ℕ := exteriorPrimes true 0 w X n
/-- The guard primes remaining after removing the centre primes. -/
def guardRemainder (w H : ℝ) (X n : ℕ) : Finset ℕ :=
  guardPrimes H X n \ centrePrimes w X n
/-- The dyadic average of W(X,n)*f(n), using the supplied weights. -/
def dyadicWeightedMean (W : ℕ → ℕ → ℝ) (f : ℕ → ℝ) (X : ℕ) : ℝ :=
  dyadicMean (fun n => W X n * f n) X
/-- Moment premises for one chosen centre, guard and suppression tolerance. All exterior intervals use the same coefficient and variance constant. -/
structure GuardWeights (c K w H ε : ℝ) (W : ℕ → ℕ → ℝ) : Prop where
  nonnegative : ∀ X n, 0 ≤ W X n
  normalization : Tendsto (fun X => dyadicMean (W X) X) atTop (𝓝 1)
  secondBound : ∃ V : ℝ, 0 < V ∧ ∀ᶠ X in atTop, dyadicMean (fun n => (W X n) ^ 2) X ≤ V
  centreMean : Tendsto (fun X => dyadicWeightedMean W (fun n => (centrePrimes w X n).card) X)
    atTop (𝓝 w)
  centreFactorial : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ X in atTop,
    dyadicWeightedMean W (fun n =>
      ((centrePrimes w X n).card : ℝ) * (((centrePrimes w X n).card : ℝ) - 1)) X ≤ c ^ 2 * w ^ 2 + ε'
  guardMean : ∀ ε' : ℝ, 0 < ε' → ∀ᶠ X in atTop,
    dyadicWeightedMean W (fun n => (guardRemainder w H X n).card) X ≤ ε + ε'
  exteriorMoment : ∀ (right : Bool) (u v : ℝ), H ≤ u → u < v →
    ∃ M : ℕ → ℕ → ℝ,
      (∀ᶠ X in atTop, ∀ n ∈ Finset.Ioc X (2 * X), (exteriorPrimes right u v X n).card ≤ M X n) ∧
      Tendsto (fun X => dyadicWeightedMean W (fun n => (M X n - c * (v - u)) ^ 2) X)
        atTop (𝓝 (K * (v - u)))
/-- The guarded divisor-sum input used by the single-prime argument. The constants are fixed before the centre, guard, suppression and exterior widths. -/
def GuardMomentSieve : Prop :=
  ∀ c₀ : ℝ, 4 < c₀ → ∃ c K : ℝ, 0 < c ∧ c < c₀ ∧ 0 ≤ K ∧
    ∀ w H ε : ℝ, 0 < w → w < H → 0 < ε → ∃ W, GuardWeights c K w H ε W
theorem ca_jump_frequencies_above_three_quarters_of_guardMomentSieve
    {a c : ℕ → ℕ} {z : ℕ → ℝ} {k B : ℕ} {α γ : ℝ}
    (ha : CATailEnumeration a) (hc : CAContactIndices k α a c)
    (hz : SharedThresholdCoordinates a z) (hsc : CAThresholdScales a z γ)
    (hB : ClassicalCAMaxMultiplicityBound B) (hPNT : PrimeCountingAsymptotic)
    (hk : 1 ≤ k) (hα : 3 / 4 < α) (hα' : α < 1)
    (hfourth : FourthMomentSieve) (hGuard : GuardMomentSieve) (hwin : MastrostefanoInput) :
    PositiveLowerFrequency (fun i => Contact k α (a i)) ∧
      PositiveLowerFrequency (fun j => faceLength c j = 1 ∧ Nat.Prime (a (c (j + 1)) / a (c j))) ∧
      ∀ M, PositiveLowerFrequency (fun j => M ≤ omega (a (c (j + 1)) / a (c j))) := by sorry
theorem ca_local_margin_weak_of_PG {a : ℕ → ℕ} {z : ℕ → ℝ} {γ α : ℝ} {k B : ℕ}
    (R : ℕ) (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hB : ClassicalCAMaxMultiplicityBound B) (hsc : CAThresholdScales a z γ)
    (hpnt : PrimeRankAsymptotic) (hPG : PrimeGapProductHypothesis) (hk : 0 < k) (hα : 0 < α) :
    Tendsto (empiricalProbability (fun i => localSignedSupportingMargin (caX α a) (caY k a) R
      (i + (R + 1)))) atTop
      (𝓝 ((exponentialGapProduct (localGapCount R)).map (unitWidthWindowMargin (1 - α) R))) := by sorry
/-- Restrict one joint gap array to the offsets needed by a single margin. -/
def subwindowGapBlock (R L u : ℕ) (hu : u ≤ L) (v : Fin (L + localGapCount R) → ℝ) :
    Fin (localGapCount R) → ℝ := fun j => v ⟨u + j.val, Nat.add_lt_add_of_le_of_lt hu j.isLt⟩
/-- The vector of unit-width margins at offsets u, all read from one joint gap array. -/
def jointUnitWidthMargins {ι : Type*} (δ : ℝ) (R L : ℕ) (u : ι → ℕ) (hu : ∀ j, u j ≤ L)
    (v : Fin (L + localGapCount R) → ℝ) : ι → ℝ :=
  fun j => unitWidthWindowMargin δ R (subwindowGapBlock R L (u j) (hu j) v)
theorem ca_joint_local_margin_weak_of_PG {a : ℕ → ℕ} {z : ℕ → ℝ} {γ α : ℝ} {k B : ℕ}
    {ι : Type*} [Fintype ι] (R L : ℕ) (u : ι → ℕ) (hu : ∀ j, u j ≤ L)
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hB : ClassicalCAMaxMultiplicityBound B) (hsc : CAThresholdScales a z γ)
    (hpnt : PrimeRankAsymptotic) (hPG : PrimeGapProductHypothesis) (hk : 0 < k) (hα : 0 < α) :
    Tendsto (empiricalProbability (fun i j => localSignedSupportingMargin (caX α a) (caY k a) R
      (i + u j + (R + 1)))) atTop
      (𝓝 ((exponentialGapProduct (L + localGapCount R)).map (jointUnitWidthMargins (1 - α) R L u hu))) := by sorry
/-- Weighted pair estimate specialized to shifts at most `(log X)^2`. `S` includes the even-shift factor of two. Uniformity is in the shift up to this bound, with the cutoff allowed to depend on `ε`. -/
def WeightedPrimePairSieve (B : ℝ) (S : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in atTop, ∀ h : ℕ, 0 < h → Even h →
    (h : ℝ) ≤ Real.log (X : ℝ) ^ 2 → weightedPrimePairs X h ≤ (B + ε) * S h * (X : ℝ)
theorem ca_contact_density_lower_of_weighted_prime_pairs {a c : ℕ → ℕ} {z : ℕ → ℝ}
    {γ α B : ℝ} {k : ℕ} {S : ℕ → ℝ}
    (ha : CATailEnumeration a) (hc : CAContactIndices k α a c)
    (hz : SharedThresholdCoordinates a z) (hsc : CAThresholdScales a z γ)
    (hk : 0 < k) (hα : 0 < α) (hα' : α < 1) (hB : 0 < B)
    (hS0 : S 0 = 0) (hSodd : ∀ h, ¬ Even h → S h = 0)
    (hS : Tendsto (prefixMean S) atTop (𝓝 1)) (hPair : WeightedPrimePairSieve B S)
    (hPNT : PrimeCountingAsymptotic) :
    max (1 - Real.sqrt (B * (1 - α))) 0 ^ 2 ≤
      liminf (prefixMean (indicator (fun i => FixedLevelFaithful.Contact k α (a (i + 1))))) atTop := by sorry
run_cmd Lean.modifyEnv fun env => Lean.Meta.auxLemmasExt.modifyState env fun _ => {}
/-- The factor 1/(p-2) at an odd prime p>2, and zero elsewhere. -/
def pairLocalWeight (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then ((p : ℝ) - 2)⁻¹ else 0
/-- The Euler product over odd primes in the prime-pair singular series. -/
def twinPrimeConstant : ℝ :=
  ∏' p : ℕ, if p.Prime ∧ 2 < p then 1 - ((p : ℝ) - 1)⁻¹ ^ 2 else 1
/-- The factor two belongs to even shifts. The values at zero and odd shifts vanish. -/
def primePairSingularSeries (h : ℕ) : ℝ :=
  if 0 < h ∧ Even h then
    2 * twinPrimeConstant * ∏ p ∈ h.primeFactors, (1 + pairLocalWeight p)
  else 0
theorem primePairSingularSeries_mean :
    Tendsto (prefixMean primePairSingularSeries) atTop (𝓝 1) := by sorry
/-- The weighted sieve input with exponent two and the Fouvry–Grupp constant. -/
def FouvryGruppPrimePairInput : Prop := WeightedPrimePairSieve 3.454 primePairSingularSeries
theorem ca_excess_gap_mean_upper_of_fouvry_grupp {a : ℕ → ℕ} {z : ℕ → ℝ} {γ t : ℝ}
    (hz : SharedThresholdCoordinates a z) (hsc : CAThresholdScales a z γ) (ht : 0 < t)
    (hPair : FouvryGruppPrimePairInput) (hPNT : PrimeCountingAsymptotic) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop,
      prefixMean (fun i => max (thresholdGaps z i - t) 0) N ≤ 1 - t / (1 + 3.454 * t) + ε := by sorry
theorem ca_contact_density_lower_3454_of_fouvry_grupp {a c : ℕ → ℕ} {z : ℕ → ℝ}
    {γ α : ℝ} {k : ℕ} (ha : CATailEnumeration a) (hc : CAContactIndices k α a c)
    (hz : SharedThresholdCoordinates a z) (hsc : CAThresholdScales a z γ)
    (hk : 0 < k) (hα : 0 < α) (hα' : α < 1)
    (hPair : FouvryGruppPrimePairInput) (hPNT : PrimeCountingAsymptotic) :
    max (1 - Real.sqrt (3.454 * (1 - α))) 0 ^ 2 ≤
      liminf (prefixMean (indicator (fun i => FixedLevelFaithful.Contact k α (a (i + 1))))) atTop := by sorry
/-- The law of the vector of fixed-radius local signed margins under bilateralExp. -/
def modelMarginLaw {ι : Type*} (δ : ℝ) (Q : ℕ) (root : ι → ℤ) :
    ProbabilityMeasure (ι → ℝ) :=
  BorelRenewal.bilateralExp.toProbabilityMeasure.map
    (fun E i => BorelRenewal.localSignedMargin δ Q (root i) E)
theorem primeGap_modelMargins_of_PG (hPG : PrimeGapProductHypothesis)
    {ι : Type*} [Fintype ι] (δ : ℝ) (Q : ℕ) (lo : ℤ) {r : ℕ} (hr : 0 < r)
    (root : ι → ℤ) (hleft : ∀ i, lo ≤ root i - (Q : ℤ) + 1)
    (hright : ∀ i, root i + (Q : ℤ) + 1 < lo + (r : ℤ)) :
    Tendsto (empiricalProbability
      (BorelRenewal.gapBlockSignedMargins δ Q lo r root ∘ primeGapBlock r)) atTop
      (𝓝 (modelMarginLaw δ Q root)) := by sorry
/-- The law of one fixed-radius local signed margin under bilateralExp. -/
def modelSignedMarginLaw (δ : ℝ) (R : ℕ) (c : ℤ) : ProbabilityMeasure ℝ :=
  BorelRenewal.bilateralExp.toProbabilityMeasure.map (BorelRenewal.localSignedMargin δ R c)
theorem ca_signed_margin_weak_of_PG {a : ℕ → ℕ} {z : ℕ → ℝ} {γ α : ℝ} {k B : ℕ}
    (R : ℕ) (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hB : ClassicalCAMaxMultiplicityBound B) (hsc : CAThresholdScales a z γ)
    (hpnt : PrimeRankAsymptotic) (hPG : PrimeGapProductHypothesis) (hk : 0 < k) (hα : 0 < α) :
    Tendsto (empiricalProbability (fun i => localSignedSupportingMargin (caX α a) (caY k a) R
      (i + 1))) atTop (𝓝 (modelSignedMarginLaw (1 - α) R (R + 1))) := by sorry
theorem ca_local_margin_mean_of_PG {a : ℕ → ℕ} {z : ℕ → ℝ} {γ α : ℝ} {k B : ℕ}
    (R : ℕ) (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hB : ClassicalCAMaxMultiplicityBound B) (hsc : CAThresholdScales a z γ)
    (hpnt : PrimeRankAsymptotic) (hPG : PrimeGapProductHypothesis) (hk : 0 < k)
    (hα : 0 < α) (hα' : α < 1) :
    Tendsto (prefixMean (fun i => max (localSignedSupportingMargin (caX α a) (caY k a) R (i + 1)) 0))
      atTop (𝓝 (BorelRenewal.windowBase (1 - α) R).toReal) := by sorry
theorem ca_contact_density_of_PG {a c : ℕ → ℕ} {z : ℕ → ℝ} {γ α : ℝ} {k B : ℕ}
    (ha : CATailEnumeration a) (hc : CAContactIndices k α a c)
    (hz : SharedThresholdCoordinates a z) (hB : ClassicalCAMaxMultiplicityBound B)
    (hsc : CAThresholdScales a z γ) (hpnt : PrimeRankAsymptotic) (hPG : PrimeGapProductHypothesis)
    (hk : 0 < k) (hα : 0 < α) (hα' : α < 1) :
    Tendsto (prefixMean (indicator (fun i => FixedLevelFaithful.Contact k α (a (i + 1))))) atTop (𝓝 α) := by sorry
theorem ca_joint_signed_margin_weak_of_PG {a : ℕ → ℕ} {z : ℕ → ℝ} {γ α : ℝ} {k B : ℕ}
    {ι : Type*} [Fintype ι] (R L : ℕ) (u : ι → ℕ) (hu : ∀ j, u j ≤ L)
    (ha : CATailEnumeration a) (hz : SharedThresholdCoordinates a z)
    (hB : ClassicalCAMaxMultiplicityBound B) (hsc : CAThresholdScales a z γ)
    (hpnt : PrimeRankAsymptotic) (hPG : PrimeGapProductHypothesis) (hk : 0 < k) (hα : 0 < α) :
    Tendsto (empiricalProbability (fun i j => localSignedSupportingMargin (caX α a) (caY k a) R
      (i + u j + 1))) atTop (𝓝 (modelMarginLaw (1 - α) R (fun j => (u j : ℤ)))) := by sorry
/-- The model contact-pattern event with natural-number roots cast to integer roots. -/
def modelContactPattern (A : ℤ → Set BorelRenewal.ExpSample) (F : Finset ℕ) (bits : ℕ → Bool) :
    Set BorelRenewal.ExpSample :=
  BorelRenewal.contactPatternEvent A (F.image (fun i : ℕ => (i : ℤ))) (fun j => bits j.toNat)
theorem ca_contact_pattern_of_PG {a c : ℕ → ℕ} {z : ℕ → ℝ} {γ α : ℝ} {k B : ℕ}
    (F : Finset ℕ) (bits : ℕ → Bool) (ha : CATailEnumeration a) (hc : CAContactIndices k α a c)
    (hz : SharedThresholdCoordinates a z) (hB : ClassicalCAMaxMultiplicityBound B)
    (hsc : CAThresholdScales a z γ) (hpnt : PrimeRankAsymptotic) (hPG : PrimeGapProductHypothesis)
    (hk : 0 < k) (hα : 0 < α) (hα' : α < 1) :
    Tendsto (prefixMean (indicator (contactPattern F bits
      (fun i => FixedLevelFaithful.Contact k α (a (i + 1)))))) atTop
      (𝓝 (BorelRenewal.bilateralExp
        (modelContactPattern (BorelRenewal.globalContactEvent (1 - α)) F bits)).toReal) := by sorry
theorem ca_joint_contact_spacing_of_PG {a c : ℕ → ℕ} {z : ℕ → ℝ} {γ α : ℝ}
    {k B r : ℕ} (n : Fin r → ℕ) (ha : CATailEnumeration a) (hc : CAContactIndices k α a c)
    (hz : SharedThresholdCoordinates a z) (hB : ClassicalCAMaxMultiplicityBound B)
    (hsc : CAThresholdScales a z γ) (hpnt : PrimeRankAsymptotic) (hPG : PrimeGapProductHypothesis)
    (hk : 0 < k) (hα : 0 < α) (hα' : α < 1) :
    Tendsto (prefixMean (indicator (fun J => ∀ j : Fin r,
      c (J + j.val + 1) - c (J + j.val) = n j + 1))) atTop
      (𝓝 (∏ j, (BorelRenewal.borelMass (1 - α) (n j)).toReal)) := by sorry
theorem ca_joint_prime_jump_of_PG {a c : ℕ → ℕ} {z : ℕ → ℝ} {γ α : ℝ}
    {k B r : ℕ} (n : Fin r → ℕ) (ha : CATailEnumeration a) (hc : CAContactIndices k α a c)
    (hz : SharedThresholdCoordinates a z) (hB : ClassicalCAMaxMultiplicityBound B)
    (hsc : CAThresholdScales a z γ) (hpnt : PrimeRankAsymptotic) (hPG : PrimeGapProductHypothesis)
    (hk : 0 < k) (hα : 0 < α) (hα' : α < 1) :
    Tendsto (prefixMean (indicator (fun J => ∀ j : Fin r, caPrimeJumpSize a c (J + j.val) = n j + 1))) atTop
      (𝓝 (∏ j, (BorelRenewal.borelMass (1 - α) (n j)).toReal)) := by sorry
theorem ca_coupled_contact_spacing_and_prime_jump_of_PG {a c : ℕ → ℕ} {z : ℕ → ℝ} {γ α : ℝ}
    {k B r : ℕ} (n m : Fin r → ℕ) (ha : CATailEnumeration a) (hc : CAContactIndices k α a c)
    (hz : SharedThresholdCoordinates a z) (hB : ClassicalCAMaxMultiplicityBound B)
    (hsc : CAThresholdScales a z γ) (hpnt : PrimeRankAsymptotic) (hPG : PrimeGapProductHypothesis)
    (hk : 0 < k) (hα : 0 < α) (hα' : α < 1) :
    Tendsto (prefixMean (indicator (fun J => ∀ j : Fin r,
      caContactSpacing c (J + j.val) = n j + 1 ∧ caPrimeJumpSize a c (J + j.val) = m j + 1))) atTop
      (𝓝 (if n = m then ∏ j, (BorelRenewal.borelMass (1 - α) (n j)).toReal else 0)) := by sorry
theorem ca_zero_skip_frequencies_of_PG {a c : ℕ → ℕ} {z : ℕ → ℝ} {γ α : ℝ} {k B : ℕ}
    (ha : CATailEnumeration a) (hc : CAContactIndices k α a c)
    (hz : SharedThresholdCoordinates a z) (hB : ClassicalCAMaxMultiplicityBound B)
    (hsc : CAThresholdScales a z γ) (hpnt : PrimeRankAsymptotic) (hPG : PrimeGapProductHypothesis)
    (hk : 0 < k) (hα : 0 < α) (hα' : α < 1) :
    Tendsto (prefixMean (indicator (fun j => caContactSpacing c j = 1))) atTop (𝓝 (Real.exp (α - 1))) ∧
    Tendsto (prefixMean (indicator (fun j => caContactSpacing c j = 1 ∧
      Nat.Prime (a (c (j + 1)) / a (c j))))) atTop (𝓝 (Real.exp (α - 1))) := by sorry
theorem ca_first_moments_of_PG {a c : ℕ → ℕ} {z : ℕ → ℝ} {γ α : ℝ} {k B : ℕ}
    (ha : CATailEnumeration a) (hc : CAContactIndices k α a c)
    (hz : SharedThresholdCoordinates a z) (hB : ClassicalCAMaxMultiplicityBound B)
    (hsc : CAThresholdScales a z γ) (hpnt : PrimeRankAsymptotic) (hPG : PrimeGapProductHypothesis)
    (hk : 0 < k) (hα : 0 < α) (hα' : α < 1) :
    Tendsto (prefixMean (fun j => (caContactSpacing c j : ℝ))) atTop (𝓝 (1 / α)) ∧
      Tendsto (prefixMean (fun j => (caPrimeJumpSize a c j : ℝ))) atTop (𝓝 (1 / α)) := by sorry
end CAFrequency
end
