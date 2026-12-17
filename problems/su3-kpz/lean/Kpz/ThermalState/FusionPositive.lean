import Kpz.ThermalState.FusionMinimum

/-!
# A single nonzero source forces positivity on every rectangle
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


variable {F : Family d} {p b : Field d}

lemma positive (h : OnStrip F) (hd : Decays F)
    (he : edgeValue F = driver p (realPart F) b)
    (hp : ∀ i u, p i u ∈ Set.Ioo (0:ℝ) 1) (hb : ∀ i u, 0 ≤ b i u)
    (hs : ∃ i u, 0 < b i u) (j : RowIndex d) (v : ℝ) :
    0 < realPart F j v := by
  by_contra! hn
  obtain ⟨i,x,hm,hw⟩ : ∃ i x, realPart F i x ≤ 0 ∧
      ∀ k y, realPart F i x ≤ realPart F k y := by
    by_cases h₀ : ∀ k y, 0 ≤ realPart F k y
    · exact ⟨j,v,hn,fun k y => hn.trans (h₀ k y)⟩
    push Not at h₀
    obtain ⟨k,y,hk⟩ := h₀
    obtain ⟨i,x,hx⟩ := exists_min h hd k y hk
    exact ⟨i,x,(hx k y).trans hk.le,hx⟩
  let m := realPart F i x
  let P := fun a => ∃ u, realPart F a u = m
  have reach (a : RowIndex d) (ha : P a) (u : ℝ) :
      horizontal (realPart F) a u = 2*m ∧
      vertical (realPart F) a u = 2*m ∧ b a u = 0 := by
    obtain ⟨y,hy⟩ := ha
    apply (driver_min hm hw hp hb a u).2
    rw [← he]
    exact edge_min h a y hy (fun t => by rw [he]; exact (driver_min hm hw hp hb a t).1) u
  have hh (a : RowIndex d) (ha : P a) : ∀ k ∈ H a, P k :=
    fun k hk => ⟨0,lower_equal hm hw _ (horizontal_card a) _ (reach a ha 0).1 _ hk⟩
  have hv (a : RowIndex d) (ha : P a) : ∀ k ∈ V a, P k :=
    fun k hk => ⟨0,lower_equal hm hw _ (vertical_card a) _ (reach a ha 0).2.1 _ hk⟩
  obtain ⟨a,u,hu⟩ := hs
  exact hu.ne (reach _ (connected hh hv i ⟨x,rfl⟩ a) u).2.2.symm

lemma curvature_pos {Z : ℝ → Family d} {B D : Field d}
    (h : Regular Z) (he : ∀ t, Equation (Z t) (line B D t)) (t : ℝ)
    (hd : Decays (second Z t))
    (hs : ∃ i u, tilt (realPart (first Z t)) D i u ≠ 0)
    (j : RowIndex d) (v : ℝ) : 0 < realPart (second Z t) j v := by
  have ha := hd.onStrip (fun i _ hz => h.second.slice t i hz)
  refine positive ha hd (curvature h he t) (probability_mem _ _)
    (curvatureSource_nonneg _ _ _ _) ?_ j v
  obtain ⟨i,u,hu⟩ := hs
  have hp := probability_mem (Z t) (line B D t) i u
  exact ⟨i,u,mul_pos (mul_pos hp.1 (sub_pos.mpr hp.2)) (sq_pos_of_ne_zero hu)⟩

end Kpz.ThermalState.Fusion
