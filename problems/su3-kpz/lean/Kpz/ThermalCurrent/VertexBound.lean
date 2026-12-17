import Kpz.ThermalCurrent.VertexGenerator

/-!
# An operator bound for the earliest nontrivial scattering

Only the physical generators and the quadratic Casimir of the
register affect the estimate. It incurs no dimension factor from
the surrounding interval.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

variable {S : Kpz.LaxFamily.Setting N d} {ι : ℕ → Type}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] {s : ℕ} (F : LaxData S ι)
    (h₁ : F.R1) (hs : 1 ≤ s) (u : ℝ)

variable [NeZero d] [Nonempty (ι s)]

theorem vertex_delta_trace_bound {i : Fin n} {M : Joint (ι s) d n} (hm : VertexOff S.V i M) :
    ‖ptrA (vertexDelta (laxGate F h₁ s hs u) i M)‖ ≤
      F.κX^2 * S.𝔤.Cadj / (2*(u^2+F.W s)) * (∑ b, ‖S.V.T b‖) *
        Real.sqrt ((N:ℝ) * (F.aux s).cT) * ‖M‖ := by
  have hd := lax_W_pos F h₁ hs u
  have hc := S.𝔤.Cadj_pos
  have hk : 0 ≤ F.κX^2 * S.𝔤.Cadj / (2*(u^2+F.W s)) := by positivity
  rw [vertex_delta_trace F h₁ hs u hm,norm_smul,Complex.norm_of_nonneg hk,
    mul_assoc _ (Real.sqrt _) _,mul_assoc _ (∑ b, ‖S.V.T b‖),Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)) hk
  refine (norm_mul_le _ _).trans (mul_le_mul (Kpz.Experiment.norm_loc_op_le _ _) ?_
    (norm_nonneg _) (norm_nonneg _))
  exact (norm_ptrA _).trans ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
    ((norm_register _).trans (generator_bound _ b)) (norm_nonneg _)))

end Kpz.ThermalCurrent
