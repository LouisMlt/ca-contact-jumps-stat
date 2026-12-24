import PaperIII.Faces
import CAFrequency.WeightedSecantLimit

/-! Fixed-length averaging on the two actual faces of a contact.
The elementary log-slope and width limits are the inputs from the local
expansion. This lemma uses the two specified chords instead of the extreme
secants in a finite observation window. -/
open CAFrequency Filter
open scoped Topology BigOperators
namespace PaperIII
noncomputable section

theorem tendsto_margin_of_adjacent_log_edges {ι : Type*} {l : Filter ι}
    {x y : ℕ → ℝ} (hx : StrictMono x) (hy : StrictMono y)
    {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (u : ι → ℕ)
    {w s h : ι → ℝ} {a : ℕ → ℝ}
    (hw : ∀ᶠ i in l, 0 < w i) (hs : ∀ᶠ i in l, 0 < s i)
    (hh : Tendsto h l (𝓝 0)) (hpos : ∀ᶠ i in l, 0 < h i)
    (hscale : Tendsto (fun i => ((u i + m : ℕ) + 1 : ℝ) * h i) l (𝓝 1))
    (hwidth : ∀ j < m+n, Tendsto (fun i => (x (u i+j+1) - x (u i+j)) / w i) l (𝓝 1))
    (hlog : ∀ j < m+n, Tendsto (fun i => Real.log (edgeSlope x y (u i+j) / s i) / h i)
      l (𝓝 (a j)))
    (hfaces : ∀ᶠ i in l, AdjacentContacts x y (u i) (u i+m) ∧
      AdjacentContacts x y (u i+m) (u i+m+n)) :
    Tendsto (fun i => margin x y (u i+m)) l
      (𝓝 ((∑ j ∈ Finset.range m, a j) / m - (∑ j ∈ Finset.range n, a (m+j)) / n)) := by
  have hL := tendsto_scaled_log_secant hx hy hm u hw hs hh hpos
    (fun j hj => hwidth j (by omega)) (fun j hj => hlog j (by omega))
  have hR := tendsto_scaled_log_secant hx hy hn (fun i => u i+m) hw hs hh hpos
    (a := fun j => a (m+j))
    (fun j hj => by simpa only [Nat.add_assoc] using hwidth (m+j) (by omega))
    (fun j hj => by simpa only [Nat.add_assoc] using hlog (m+j) (by omega))
  have h := (hL.sub hR).mul hscale
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [hfaces, hpos, hs] with i hi hp hsi
  rw [margin_eq_adjacent_chords hx hy hi.1 hi.2]
  rw [Real.log_div (secant_pos hx hy hi.1.1).ne' hsi.ne',
    Real.log_div (secant_pos hx hy hi.2.1).ne' hsi.ne']
  field_simp [hp.ne']
  ring

end
end PaperIII
