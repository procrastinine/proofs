import Kpz.Yangian.DiagramTransport
import Kpz.Yangian.TorusSquare

/-!
# A representation criterion for the rational physical gate

The same one-site condition suffices whether it came from a nearest-neighbor
equation or from the conserved ordered pair of a longer-range interaction.
The proof constructs the gate for the original normalization of the generators.
-/

noncomputable section
open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.ThermalCurrent

namespace Kpz.Yangian.RootConstruction

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    [NeZero d] {k : Two d} {y : Fin N → ℝ} {σ : ℝ}

open Kpz.ThermalCurrent.ShortRoot

/-- A physical site whose highest weight is the highest short root
in one of the two exceptional Gram tables. -/
def ShortSite (V : Rep G (Fin d)) : Prop :=
  ∃ (r : ℕ) (J : Type) (_ : Fintype J) (R : RootBasis V (Fin r) J)
    (ρ : Fin r → ℝ) (x : Matrix (Fin d) Unit ℂ), RootFrame R ρ ∧
    SimpleRoots.ShortHighest R x

omit [NeZero d] in
theorem Exceptional.short (h : Exceptional V) : ShortSite V := by
  obtain ⟨r,J,τ,R,ρ,x,fr,_,_,h⟩ := h
  exact ⟨r,J,τ,R,ρ,x,fr,h⟩

theorem ShortSite.rational (h : ShortSite V) : Nonempty (RationalSquare V) := by
  obtain ⟨_,J,_,R,ρ,x,fr,h⟩ := h
  exact h.rational fr

/-- The physical gate has the original metric. Only the auxiliary
representations use the normalization by the long roots. -/
theorem CommutingRoots.squares [NeZero N] (h : CommutingRoots V) (hV : 0 < V.cT) :
    Nonempty (RationalSquare V) ∧ ∃ (t : ℝ) (hp : 0 < t),
      GradedSite (Rescale.representation V hp.ne') ∨
      ShortSite (Rescale.representation V hp.ne') := by
  obtain ⟨t,hp,h⟩ := CommutingRoots.normalized_support h hV
  rcases h with ⟨_,_,_,_,_,_,_,h⟩|h
  · obtain ⟨Q⟩ := h.rational
    exact ⟨⟨Rescale.original hp.ne' Q⟩,t,hp,Or.inl h.rows⟩
  rcases h.alternatives with ⟨_,_,_,_,_,_,_,h,⟨Q⟩⟩|h
  · exact ⟨⟨Rescale.original hp.ne' Q⟩,t,hp,Or.inl h⟩
  obtain ⟨Q⟩ := h.short.rational
  exact ⟨⟨Rescale.original hp.ne' Q⟩,t,hp,Or.inr h.short⟩

theorem rational_iff_commuting [NeZero N] (hV : 0 < V.cT) :
    Nonempty (RationalSquare V) ↔ CommutingRoots V := by
  constructor
  · rintro ⟨Q⟩
    exact commuting_of_test (Q.test (1 : Fin N → ℝ)) Q.invariant Q.herm hV.ne'
      one_ne_zero two_ne_zero
  exact fun h => (CommutingRoots.squares h hV).1

theorem square_of_test (hd : 2 ≤ d) (hh : kᴴ = k) (hi : Invariant V k)
    (hy : y ≠ 0) (hσ : σ ≠ 0) (ht : Test V k σ (V.act y)) :
    Nonempty (RationalSquare V) ∧ ∃ (t : ℝ) (hp : 0 < t),
      GradedSite (Rescale.representation V hp.ne') ∨
      ShortSite (Rescale.representation V hp.ne') := by
  let S := ht.setting hd hh hi hy hσ
  have : NeZero N := ⟨S.N_pos.ne'⟩
  exact CommutingRoots.squares (commuting_of_test ht hi hh S.cV_pos.ne' hy hσ) S.cV_pos

omit [NeZero d] in
/-- An invariant Hermitian bond passing one test at a nonzero coefficient
is the logarithmic derivative of a rational square, up to scale and shift. -/
theorem classify_bond (hd : 2 ≤ d) (hh : kᴴ = k) (hi : Invariant V k)
    (hy : y ≠ 0) (hσ : σ ≠ 0) (ht : Test V k σ (V.act y)) :
    ∃ Q : RationalSquare V, ∃ μ : ℝ, k = Q.interaction σ μ := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨⟨Q⟩,_⟩ := square_of_test hd hh hi hy hσ ht
  exact ⟨Q,(Q.classify hy).mp ⟨hi,hh,ht⟩⟩

end Kpz.Yangian.RootConstruction
