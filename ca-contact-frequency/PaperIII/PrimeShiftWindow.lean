import PaperIII.CriticalTransfer
import PaperIII.ShiftMoments

open Filter Set CAFrequency
open scoped Topology BigOperators
namespace PaperIII
noncomputable section

theorem primeAt_prime (j : ℕ) : (primeAt j).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime j

theorem primeAt_strict : StrictMono primeAt :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

/-- A fixed normalized gap box gives an O(log X) box for its shifts. -/
theorem primeGapBlock_shift_le {R j X : ℕ} {K : ℝ} (hK : 0 ≤ K) (hX : 2 ≤ X)
    (hp : primeAt j ≤ X) (hbox : ∀ i, primeGapBlock R j i ≤ K)
    (hsmall : 2*(R : ℝ)*K*Real.log (X : ℝ) ≤ X) :
    ∀ h ≤ R, (primeAt (j+h) : ℝ) - primeAt j ≤ 2*(h : ℝ)*K*Real.log (X : ℝ) := by
  intro h
  induction h with
  | zero => intro _; simp
  | succ h ih =>
      intro hh
      have hh' : h < R := by omega
      have hX0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
      have hX2 : (2 : ℝ) ≤ X := by exact_mod_cast hX
      have hlog : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by linarith)
      have hr : (h : ℝ) ≤ R := by exact_mod_cast hh'.le
      have hpX : (primeAt j : ℝ) ≤ X := by exact_mod_cast hp
      have hhX : (primeAt (j+h) : ℝ) ≤ 2 * X := by
        have hprod := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by norm_num : (0 : ℝ) ≤ 2)) hK) hlog
        linarith only [ih hh'.le, hpX, hprod, hsmall]
      have hp0 : (0 : ℝ) < primeAt (j+h) := by exact_mod_cast (primeAt_prime _).pos
      have hp1 : (1 : ℝ) < primeAt (j+h) := by exact_mod_cast (primeAt_prime _).one_lt
      have hlog2 : Real.log (primeAt (j+h) : ℝ) ≤ 2*Real.log (X : ℝ) := by
        have h := Real.log_le_log hp0 hhX
        rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hX0.ne'] at h
        linarith only [h, Real.log_le_log (by norm_num : (0:ℝ)<2) hX2]
      have hsingle := hbox ⟨h,hh'⟩
      change ((primeAt (j+h+1) : ℝ) - primeAt (j+h)) / Real.log (primeAt (j+h) : ℝ) ≤ K at hsingle
      have hgap := ((div_le_iff₀ (Real.log_pos hp1)).mp hsingle).trans
        (mul_le_mul_of_nonneg_left hlog2 hK)
      push_cast
      rw [← Nat.add_assoc]
      linarith only [hgap, ih hh'.le,
        show 2*((h : ℝ)+1)*K*Real.log (X : ℝ) =
          2*(h : ℝ)*K*Real.log (X : ℝ) + K*(2*Real.log (X : ℝ)) by ring]

/-- The noninitial prime shifts in the gap block starting at rank j. -/
def primeShifts (r j : ℕ) (i : Fin r) : ℕ := primeAt (j+i.val+1) - primeAt j

theorem primeShifts_ordered (r j : ℕ) : orderedShifts (primeShifts r j) := by
  intro i l hil
  have he (k : Fin (r+1)) : fullShifts (primeShifts r j) k = primeAt (j+k.val) - primeAt j := by
    refine Fin.cases ?_ (fun _ => ?_) k
    · simp [fullShifts]
    · rfl
  rw [he, he]
  have h₁ := primeAt_strict.monotone (Nat.le_add_right j i.val)
  have h₂ := primeAt_strict (show j+i.val < j+l.val by exact Nat.add_lt_add_left hil j)
  omega

theorem primeShifts_prime (r j : ℕ) (i : Fin r) :
    (primeAt j + primeShifts r j i).Prime := by
  rw [primeShifts, add_comm, Nat.sub_add_cancel
    (primeAt_strict.monotone (by omega : j ≤ j+i.val+1))]
  exact primeAt_prime _

theorem primeShifts_differences {r j : ℕ} (i : Fin (r+1)) :
    shiftDifferences (fun k => (primeShifts (r+1) j k : ℝ)) i =
      (primeAt (j+i.val+1) : ℝ) - primeAt (j+i.val) := by
  refine Fin.cases ?_ (fun k => ?_) i
  · simp [shiftDifferences, primeShifts, Nat.cast_sub
      (primeAt_strict.monotone (by omega : j ≤ j+0+1))]
  · have h (l : Fin (r+1)) : (primeShifts (r+1) j l : ℝ) =
        (primeAt (j+l.val+1) : ℝ) - primeAt j := by
      exact Nat.cast_sub (primeAt_strict.monotone (by omega))
    rw [shiftDifferences, Fin.cases_succ, h, h]
    simp only [Fin.val_succ, Fin.val_castSucc]
    rw [← Nat.add_assoc]
    ring

/-- The converted slab when logarithmic normalizers are uniformly close to
log X. Both the actual shift coordinates and the original gap vector occur. -/
theorem primeShifts_slab {r j : ℕ} {L K τ η c : ℝ} (hL : 0 < L)
    (hK : 0 ≤ K) (hτ : 0 ≤ τ) {v : Fin (r+1) → ℝ}
    (hbox : ∀ i, primeGapBlock (r+1) j i ≤ K)
    (hlogs : ∀ i : Fin (r+1), |Real.log (primeAt (j+i.val) : ℝ) / L - 1| ≤ τ)
    (hscale : (∑ i, |v i|) * K * τ ≤ η)
    (hslab : |(∑ i, v i * primeGapBlock (r+1) j i) - c| ≤ η) :
    |(∑ i, v i * shiftDifferences (fun k => (primeShifts (r+1) j k : ℝ)) i) - c*L| ≤ 2*η*L := by
  let G := primeGapBlock (r+1) j
  let D := fun i => shiftDifferences (fun k => (primeShifts (r+1) j k : ℝ)) i
  let logp := fun i : Fin (r+1) => Real.log (primeAt (j+i.val) : ℝ)
  have hp (i : Fin (r+1)) : 0 < logp i :=
    Real.log_pos (by exact_mod_cast (primeAt_prime _).one_lt)
  have hg (i : Fin (r+1)) : 0 ≤ G i := by
    apply div_nonneg _ (hp i).le
    apply sub_nonneg.mpr
    exact_mod_cast primeAt_strict.monotone (Nat.le_succ (j+i.val))
  have hD (i : Fin (r+1)) : D i = G i * logp i := by
    dsimp [D, G, logp, primeGapBlock, normalizedPrimeGap]
    rw [primeShifts_differences, div_mul_cancel₀ _ (hp i).ne']
  have hdiff : |(∑ i, v i * D i / L) - ∑ i, v i * G i| ≤ η := by
    rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have hterm (i : Fin (r+1)) : |v i * D i / L - v i * G i| ≤ |v i| * K * τ := by
      rw [hD, show v i * (G i * logp i) / L - v i * G i = (v i * G i) * (logp i / L - 1) by ring,
        abs_mul, abs_mul, abs_of_nonneg (hg i)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hbox i) (abs_nonneg _)) (hlogs i)
        (abs_nonneg _) (mul_nonneg (abs_nonneg _) hK)
    have H := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hterm i)
    rw [← Finset.sum_mul, ← Finset.sum_mul] at H
    exact H.trans hscale
  have hnorm : |(∑ i, v i * D i / L) - c| ≤ 2*η := by
    have H := abs_add_le ((∑ i, v i * D i / L) - ∑ i, v i * G i) ((∑ i, v i * G i) - c)
    rw [sub_add_sub_cancel] at H
    exact H.trans (by linarith only [hdiff,hslab])
  rw [← Finset.sum_div, ← mul_div_cancel_right₀ c hL.ne', ← sub_div, abs_div, abs_of_nonneg hL.le] at hnorm
  exact (div_le_iff₀ hL).mp hnorm

end
end PaperIII
