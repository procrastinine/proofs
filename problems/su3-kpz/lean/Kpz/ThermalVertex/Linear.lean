import Kpz.ThermalVertex.Equation
import Kpz.ThermalCurrent.SweepRemainder

/-!
# The linear term of a single vertex

The rapidity normalization is fixed by the Yangian exchange equation.
The auxiliary charge is unscaled, and the physical spin is at site i.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalVertex

variable {N d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]

def linear (A : Rep G α) (V : Rep G (Fin d)) (u : ℝ) (v : Fin N → ℝ) (i : Fin n) :
    Joint α d n :=
  thA i ((Complex.I/(u:ℂ)) • adM (auxHom α (Fin d) (A.act v)) (pairX A V))

theorem linear_apply (A : Rep G α) (V : Rep G (Fin d)) (u : ℝ) (v : Fin N → ℝ) (i : Fin n) :
    linear A V u v i =
      (Complex.I/(u:ℂ)) • adM (auxHom α (Cfg d n) (A.act v)) (thA i (pairX A V)) := by
  rw [linear,map_smul,ad_apply,map_sub,map_mul,map_mul,thA_aux,ad_apply]

theorem linear_off (A : Rep G α) (V : Rep G (Fin d)) (u : ℝ) (v : Fin N → ℝ) {i j : Fin n}
    (hij : i ≠ j) : VertexOff V i (linear A V u v j) :=
  VertexOff.vertex V hij _

end Kpz.ThermalVertex
