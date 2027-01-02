module

public import CAFrequency.PrimeWindows

@[expose] public section

open Filter Topology
open scoped BigOperators

namespace CAFrequency

noncomputable section

/-- Moving prime count in (n, n + t log X] for the dyadic averaging block. -/
def shiftedPrimeCount (t : ℝ) (X n : ℕ) : ℝ :=
  ((Finset.Ioc n (n + ⌊t * Real.log (X : ℝ)⌋₊)).filter Nat.Prime).card

def dyadicMean (f : ℕ → ℝ) (X : ℕ) : ℝ :=
  (∑ n ∈ Finset.Ioc X (2 * X), f n) / X

/-- The projection of the draft's (M0) used here. The majorant is supplied
at each fixed positive width; the constants are common to all widths. -/
def UnweightedMajorantMoment (c K : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → ∃ M : ℕ → ℕ → ℝ,
    (∀ᶠ X : ℕ in atTop, ∀ n ∈ Finset.Ioc X (2 * X), shiftedPrimeCount t X n ≤ M X n) ∧
    Tendsto (fun X : ℕ => dyadicMean (fun n => (M X n - c * t) ^ 2) X) atTop (𝓝 (K * t))

def primeCountUpperTail (r t : ℝ) (X : ℕ) : ℝ :=
  dyadicMean (fun n => if r * t ≤ shiftedPrimeCount t X n then shiftedPrimeCount t X n else 0) X

theorem upper_tail_first_moment_of_unweighted_majorant {c K r : ℝ}
    (hc : 0 ≤ c) (hr : c < r) (hK : 0 ≤ K) (hm : UnweightedMajorantMoment c K) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ᶠ X : ℕ in atTop, primeCountUpperTail r t X ≤ C := by
  have hr0 : 0 < r := hc.trans_lt hr
  let a := (r - c) / r
  have ha : 0 < a := div_pos (sub_pos.mpr hr) hr0
  have hae : a * r = r - c := div_mul_cancel₀ _ hr0.ne'
  have ha1 : a ≤ 1 := (div_le_iff₀ hr0).mpr (by linarith)
  let C := (K + 1) / (a ^ 2 * r)
  have hD : 0 < a ^ 2 * r := by positivity
  refine ⟨C, div_pos (by linarith) hD, fun t ht => ?_⟩
  obtain ⟨M, hdom, hvar⟩ := hm t ht
  have hlim : K * t < (K + 1) * t := by
    nlinarith only [ht, show (K + 1) * t = K * t + t by ring]
  filter_upwards [hdom, hvar.eventually (gt_mem_nhds hlim)] with X hdom' hvar'
  let D := a ^ 2 * (r * t)
  have hD0 : 0 < D := by dsimp [D]; positivity
  have hμ : c * t ≤ (1 - a) * (r * t) := by
    have h := congrArg (· * t) hae
    simp only [sub_mul, mul_assoc] at h
    linarith only [h, show (1 - a) * (r * t) = r * t - a * (r * t) by ring]
  have hsum :
      (∑ n ∈ Finset.Ioc X (2 * X), D *
        (if r * t ≤ shiftedPrimeCount t X n then shiftedPrimeCount t X n else 0)) ≤
        ∑ n ∈ Finset.Ioc X (2 * X), (M X n - c * t) ^ 2 := by
    apply Finset.sum_le_sum
    intro n hn
    split_ifs with hn'
    · exact (mul_le_mul_of_nonneg_left (hdom' n hn) hD0.le).trans
        (crowded_mass_le_square (mul_nonneg hr0.le ht.le) (hn'.trans (hdom' n hn)) ha.le ha1 hμ)
    · rw [mul_zero]
      exact sq_nonneg _
  have hmean := div_le_div_of_nonneg_right hsum (Nat.cast_nonneg X)
  simp only [← Finset.mul_sum, mul_div_assoc] at hmean
  change D * primeCountUpperTail r t X ≤
    dyadicMean (fun n => (M X n - c * t) ^ 2) X at hmean
  have hbound : D * primeCountUpperTail r t X ≤ (K + 1) * t := hmean.trans hvar'.le
  apply le_of_mul_le_mul_left _ hD0
  refine hbound.trans_eq ?_
  dsimp [D, C]
  rw [← mul_assoc, mul_comm (a ^ 2 * r * t), mul_assoc]
  field_simp

/-- Each crowded prime anchor supplies h integer starts. An eligible start
receives at most its whole prime count, and only in the upper tail.
The dyadic boundary strip is excluded in the hypothesis on A. -/
theorem prime_anchor_pairs_bound (A : Finset ℕ) (X h w₀ w m : ℕ)
    (hw : h + w₀ ≤ w)
    (hA : ∀ p ∈ A, X + h < p ∧ p ≤ 2 * X ∧ Nat.Prime p ∧
      m ≤ ((Finset.Icc p (p + w₀)).filter Nat.Prime).card) :
    h * A.card ≤ ∑ n ∈ Finset.Ioc X (2 * X),
      if m ≤ ((Finset.Ioc n (n + w)).filter Nat.Prime).card then
        ((Finset.Ioc n (n + w)).filter Nat.Prime).card else 0 := by
  let B := Finset.Ioc X (2 * X)
  let eligible (p n : ℕ) := n < p ∧ p ≤ n + h
  let _ (p n : ℕ) : Decidable (eligible p n) := inferInstanceAs (Decidable (_ ∧ _))
  have hcount (p : ℕ) (hp : p ∈ A) : (B.filter (eligible p)).card = h := by
    obtain ⟨hleft, hright, _, _⟩ := hA p hp
    have he : B.filter (eligible p) = Finset.Ico (p - h) p := by
      ext n
      simp only [B, eligible, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Ico]
      omega
    rw [he, Nat.card_Ico]
    omega
  have htail (n : ℕ) :
      (A.filter (fun p => eligible p n)).card ≤
        if m ≤ ((Finset.Ioc n (n + w)).filter Nat.Prime).card then
          ((Finset.Ioc n (n + w)).filter Nat.Prime).card else 0 := by
    let S := A.filter (fun p => eligible p n)
    let T := (Finset.Ioc n (n + w)).filter Nat.Prime
    have hsub : S ⊆ T := by
      intro p hp
      obtain ⟨hp, hn, hph⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hn, by omega⟩, (hA p hp).2.2.1⟩
    change S.card ≤ if m ≤ T.card then T.card else 0
    rcases S.eq_empty_or_nonempty with hS | ⟨p, hp⟩
    · rw [hS, Finset.card_empty]
      exact Nat.zero_le _
    · obtain ⟨hpA, hnp, hpnh⟩ := Finset.mem_filter.mp hp
      have hblock : ((Finset.Icc p (p + w₀)).filter Nat.Prime) ⊆ T := by
        intro q hq
        obtain ⟨hqb, hqp⟩ := Finset.mem_filter.mp hq
        obtain ⟨hpq, hqv⟩ := Finset.mem_Icc.mp hqb
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hnp.trans_le hpq, by omega⟩, hqp⟩
      have hsize := (hA p hpA).2.2.2.trans (Finset.card_le_card hblock)
      rw [ite_eq_left hsize]
      exact Finset.card_le_card hsub
  classical
  calc
    _ = ∑ p ∈ A, (B.filter (eligible p)).card := by
      rw [Finset.sum_congr rfl hcount, Finset.sum_const, nsmul_eq_mul]
      simp [mul_comm]
    _ = ∑ n ∈ B, (A.filter (fun p => eligible p n)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum (fun n _ => htail n)

end
end CAFrequency
