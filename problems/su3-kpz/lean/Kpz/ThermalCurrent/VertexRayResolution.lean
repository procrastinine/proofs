import Kpz.ThermalCurrent.VertexRaySymmetric
import Kpz.ThermalCurrent.VertexPowerLevi

/-!
# Local data for a regular square

If every highest line on the restriction to the Levi factor has
multiplicity at most one, the tensor square has a simultaneous
resolution by highest weights and interchange signs. A coordinate
description then fixes the phase at the top line, hence fixes the
constant part of the logarithmic derivative.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent


namespace Reduction

open scoped ComplexOrder


open PairSpectrum

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {α : Type} [Fintype α] [DecidableEq α] {B : Rep G α}
    {I J F : Type} [Fintype I] [Fintype J] [Fintype F] {R : RootBasis V I J}
    {H : I → Mat α} {E : J → Mat α} {P : PairSpectrum V B F}

variable {Q : PairSpectrum V V F} {wt : F → I → ℝ} {ρ : I → ℝ}
    {i j : F} {a b k : J} {X Z : Two d}

variable {x : Matrix (Fin d) Unit ℂ} {μ : I → ℝ}

theorem square_of_simple [NeZero d] [Nonempty J] (h : RootFrame R ρ)
    (hx : R.HighestColumn μ x)
    (hs : ∀ η, Module.finrank ℂ (R.leviHighest R.H R.E μ η) ≤ 1) :
    ∃ (m : ℕ) (T : TensorSquare V (Fin m)) (ν : Fin m → I → ℝ),
      T.pair.HighestSectors R R.H R.E ν ∧ T.shift = 2 * (N:ℝ) * V.cT ∧
      ∃ j, ν j = μ + μ ∧ T.ε j = 1 := by
  obtain ⟨F,instF,Q,wt,D⟩ := (Matching.self R).product h
  obtain ⟨m,T,ν,P,he⟩ := square_normalized D (PowerPair.distinct h hx D hs)
  exact ⟨m,T,ν,P,he,symmetric_top P hx⟩

theorem bond_of_chart [NeZero d] {Q : RationalSquare V} {C : Coordinates (Fin Q.size) I}
    (hc : C.Matches Q.S.pair) :
    Q.h8 = Q.S.bond (fun k => C.energy k - C.energy Q.root) := by
  obtain ⟨z,he⟩ := Q.S.unique_labels (TensorSquare.energy_rule Q.labels) (Coordinates.rule hc)
  have h₀ := he Q.root
  rw [Q.labels.energy_root,Complex.zero_re] at h₀
  apply congrArg Q.S.bond
  funext k
  rw [he k]
  linarith

end Reduction
end Kpz.ThermalCurrent
