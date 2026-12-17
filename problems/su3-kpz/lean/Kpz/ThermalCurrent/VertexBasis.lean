import Kpz.ThermalCurrent.VertexCurrentSpan

/-!
# Currents in a fixed spin basis

A padded current is still linear in its spin direction. Padding is
contractive for each component and therefore also in the maximum
norm over all directions in a fixed basis.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

namespace Turn
variable [NeZero d]

theorem currents_lin (η : Bond d) (V : Rep G (Fin d)) (v : Fin N → ℝ) (r x : ℕ) :
    padL d 0 r x 2 (η.jcur2 (V.act v)) = ∑ a, (v a:ℂ) • currents η V r x a := by
  simp only [Rep.act, currents,Bond.jcur2,loc_sum,loc_smul,Finset.mul_sum,Finset.sum_mul,
    mul_smul_comm,smul_mul_assoc,← Finset.sum_sub_distrib,← smul_sub, Finset.smul_sum,
    map_sum,map_smul,smul_comm Complex.I]

theorem currents_norm (η : Bond d) (V : Rep G (Fin d)) (r x : ℕ) (hx : x+2 ≤ r) :
    ‖currents η V r x‖ ≤ ‖fun a => η.jcur2 (V.T a)‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun a => ?_
  exact (Kpz.Experiment.norm_padL_le hx 0 (η.jcur2 (V.T a))).trans
    (norm_le_pi_norm (fun b => η.jcur2 (V.T b)) a)

end Turn
end Kpz.ThermalCurrent
