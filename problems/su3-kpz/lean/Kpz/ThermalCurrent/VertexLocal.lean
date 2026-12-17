import Kpz.ThermalCurrent.VertexExact

/-!
# Lifting the one-site trace identity to a pair

A physical factor at a distinct site passes unchanged through
the earlier difference. Thus the first-order perturbation at the
later site can be computed by a sum of ordinary spin insertions.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

theorem ptrA_vertex (i : Fin n) (M : Matrix (α × Fin d) (α × Fin d) ℂ) :
    ptrA (thA i M) = loc i (ptrA M) := by
  rw [ptrA_blocks, ptrA_blocks, loc_smul, loc_sum]
  rfl

theorem ptrA_vertex_delta (R : Gate α d) (i : Fin n) (X : Matrix α α ℂ) :
    ptrA (vertexDelta R i (auxHom α _ X)) =
      loc i (ptrA (R.Rᴴ * auxHom α (Fin d) X * R.R - auxHom α _ X)) := by
  rw [← ptrA_vertex,map_sub,map_mul,map_mul,thA_aux,thA_conjTranspose]
  rfl

theorem vertex_delta_joint (R : Gate α d) {i j : Fin n} (hij : i ≠ j)
    (M : Joint α d n) (Y : One d) :
    ptrA (vertexDelta R i (M * siteHom α _ (loc j Y))) = ptrA (vertexDelta R i M) * loc j Y := by
  have h := R.commute_siteHom_Rg (loc_comm_eu hij.symm Y)
  rw [← Kpz.Rows.Finite.ptrA_mul_siteHom,vertexDelta_apply,vertexDelta_apply,
    Matrix.sub_mul]
  simp only [Matrix.mul_assoc,h.1.eq]

end Kpz.ThermalCurrent
