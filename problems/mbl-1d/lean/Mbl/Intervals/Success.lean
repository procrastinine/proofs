module

public import Mbl.Intervals.LocalProbability

/-!
# The long-interval success estimate from ordered lists

One local event gives simultaneous success for the whole collection
of prescribed systems. The same event can be used to test an additional
observable. Its probability estimates remain valid after conditioning
on arbitrary information outside the prescribed physical chain.
-/

@[expose] public section

noncomputable section

namespace Mbl.Intervals

open MeasureTheory Finset Mbl.Probability.Front
open scoped Topology

open Lists

variable {I L Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {σ : ℤ → MeasurableSpace Ω} {J : Set ℤ} {S : I → Set ℤ} {y : I → ℤ}
    {w : I → ℕ} {R : ℕ} {labels : I → Finset L} {F : I → L → Set Ω}

/-- The premises separate the ordered-list estimate and combinatorial
enumeration from the probability of simultaneous success. Each local
specification is either a preliminary test or an enumeration of the
one-row and pruned tests. T = pA and λ = exp(−T). -/
theorem success_of_lists (a : Parameters) (hg : Geometry S y w R)
    (hσ : ∀ x, σ x ≤ mΩ) (hs : ∀ i, S i ⊆ J)
    (hR : 8 * (2*(R : ℝ)+1) ≤ Real.exp (10*a.T))
    (t : Finset I) {n : ℕ} (hn : (t.image y).card ≤ n)
    (hcount : ∀ i, ((labels i).card : ℝ) ≤ Real.exp (8*a.T))
    (hm : ∀ i j, j ∈ labels i → MeasurableSet[localSpace σ (S i)] (F i j))
    (htests : ∀ i j, j ∈ labels i →
      (w i = 1 ∧ LocalUpper σ P (S i) (F i j) (Real.exp (-30*a.T))) ∨
        Nonempty (Enumeration σ P (S i) (F i j) a (w i)))
    {D : Type*} (fail : D → Set Ω) (before : D → D → Prop) (rank : D → ℕ)
    (hr : ∀ i j, before j i → rank j < rank i)
    (hc : ∀ d, first fail before d ⊆ ⋃ i ∈ t, grouped labels F i) :
    ∃ G : Set Ω, MeasurableSet[localSpace σ J] G ∧ G ⊆ ⋂ d, (fail d)ᶜ ∧
      LocalLower σ P J G (Real.exp (-(Real.exp (-a.T)^2*n))) ∧
      ∀ {W : Set ℤ} {X : Set Ω} {z : ℤ} {u : ℝ}, W ⊆ J → Within W z R 1 →
        LocalUpper σ P W X u → 0 ≤ u → ∀ V : Set Ω, MeasurableSet[localSpace σ Jᶜ] V →
          P.real (X ∩ (G ∩ V)) ≤ 2*u * P.real (G ∩ V) := by
  have hh : Specifications σ P S w a.T a.B labels F := by
    refine ⟨hcount,hm,fun i j hj => ?_⟩
    rcases htests i j hj with h | h
    · exact Or.inl h
    · exact Or.inr h.some.localprob
  exact hh.simultaneous hg hσ hs a.cells a.strong hR t hn fail before rank hr hc

end Mbl.Intervals
