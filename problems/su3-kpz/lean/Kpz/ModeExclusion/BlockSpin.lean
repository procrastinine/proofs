import Kpz.ModeExclusion.PhysicalWitness

/-!
# Microscopic spin on the observation grid

The block length is the square of the scaling parameter. At
unit one-site susceptibility each block has unit variance.
-/

noncomputable section
open Matrix Finset Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ModeExclusion.Microscopic

variable {d : ℕ} [NeZero d] {q r : Matrix (Fin d) (Fin d) ℂ} {x y : ℤ} {v w : Hs d}

def blockSpin (q : Matrix (Fin d) (Fin d) ℂ) (N i : ℕ) : Hs d :=
  (N:ℂ)⁻¹ • ∑ j ∈ range (N^2), qv q ((↑(i*N^2):ℤ)+j)

def blockCorr (q : Matrix (Fin d) (Fin d) ℂ) (N t i j : ℕ) : ℝ :=
  (⟪forward (blockSpin q N i) N t,blockSpin q N j⟫_ℂ).re

def corrGrid (q : Matrix (Fin d) (Fin d) ℂ) (N t M : ℕ) : ℝ :=
  (M:ℝ)⁻¹ * ∑ i ∈ range M, ∑ j ∈ range M, (blockCorr q N t i j)^2

end Kpz.ModeExclusion.Microscopic
