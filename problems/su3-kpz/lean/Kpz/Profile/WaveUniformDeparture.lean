import Kpz.Profile.WaveUniformBoard

/-!
# Approximating the two sides of a rectangle at once

Every positive time can be assigned to one side of an array without
changing the requested time on the other side. The widths vanish
uniformly, and the two signals converge independently in second norm.
Either time may be zero.
-/

noncomputable section

open MeasureTheory Filter Set Kpz.Profile.Scatter
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate.Angular.RankOne

variable {Ω : Type*} [MeasurableSpace Ω] {D : Cut Ω} {F : Ω → ℝ × ℝ → ℂ}
  {μ : Measure Ω} {n : ℕ} [NeZero n] {A B : List RowLabel} {δ : ℝ} {P : Board n}

def Board.Fits (P : Board n) (a b t u δ : ℝ) : Prop :=
  duration n P.s P.L = t ∧ duration n P.s P.M = u ∧
    (∀ i, (P.s i).r ≤ δ) ∧ (∀ i ∈ P.L, |(P.s i).v-a| ≤ δ) ∧
    (∀ i ∈ P.M, |(P.s i).v-b| ≤ δ)

lemma Places.duration (h : Places μ F P A B δ) (L : List (Fin P.count)) :
    duration n P.s L = duration n id (L.map h.original) := by
  simp only [RankOne.duration,List.map_map,Function.comp_def,id_eq,h.width]

lemma Places.fits (h : Places D.ν F P A B δ) {a b t u : ℝ}
    (hA : Travels D F n a t δ A) (hB : Travels D F n b u δ B) :
    P.Fits a b t u δ := by
  refine ⟨by rw [h.duration,h.left,hA.length],by rw [h.duration,h.right,hB.length],
    fun i => ?_,fun i hi => ?_,fun i hi => ?_⟩
  · rw [h.width]
    rcases List.mem_append.mp (h.covers i) with hL | hM
    · exact (hA.fixed _ hL).2
    exact (hB.fixed _ hM).2
  · have hm := List.mem_map_of_mem (f := h.original) hi
    rw [h.left] at hm
    rw [← (hA.fixed _ hm).1]
    exact h.rapidity i
  have hm := List.mem_map_of_mem (f := h.original) hi
  rw [h.right] at hm
  rw [← (hB.fixed _ hm).1]
  exact h.rapidity i

theorem Origin.rectangle (h : Origin D F n) (hs : Stationary D F)
    (hm : ∀ b, Measurable (D.p b)) (hf : Regular D.ν F)
    (a b : ℝ) {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (hd : 0 < δ) :
    ∃ P : Board n, P.Fits a b t u δ ∧
      Close D.ν (signal F P.s P.L) (displacement D a t) δ ∧
      Close D.ν (signal F P.s P.M) (displacement D b u) δ := by
  let e := min (δ/2) 1
  have he : 0 < e := lt_min (half_pos hd) zero_lt_one
  obtain ⟨A,hA⟩ := h.travels hs hm hf.measurable a ht he
  obtain ⟨B,hB⟩ := h.travels hs hm hf.measurable b hu he
  have hw (i) (hi : i ∈ A ++ B) : i.r ≤ 1 := by
    rcases List.mem_append.mp hi with hL | hM
    · exact (hA.fixed _ hL).2.trans (min_le_right _ _)
    exact (hB.fixed _ hM).2.trans (min_le_right _ _)
  obtain ⟨P,⟨hp⟩⟩ := hf.places n A B hw he
  obtain ⟨hL,hM,h₁,h₂,h₃⟩ := hp.fits hA hB
  have hh : e + e ≤ δ := by linarith only [show e ≤ δ/2 by exact min_le_left _ _]
  have hl : e ≤ δ := by linarith only [he,hh]
  refine ⟨P,⟨hL,hM,fun i => (h₁ i).trans hl,fun i hi => (h₂ i hi).trans hl,
    fun i hi => (h₃ i hi).trans hl⟩,?_,?_⟩
  · have ht := hp.front.trans (Close.mk hA.finite hA.bound)
    exact ⟨ht.finite,ht.bound.trans hh⟩
  have hu := hp.side.trans (Close.mk hB.finite hB.bound)
  exact ⟨hu.finite,hu.bound.trans hh⟩

end Kpz.Profile.UniformColour.Certificate.Angular.RankOne
