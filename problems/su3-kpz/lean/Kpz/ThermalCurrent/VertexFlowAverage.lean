import Kpz.ThermalCurrent.VertexFlowMean
import Kpz.ThermalCurrent.VertexIterate

/-!
# Invariant physical expectation with arbitrary spectator registers

A fresh register changes the average by at most a linear local error
and a quadratic commutator error. Both estimates are uniform in the
number and dimensions of the registers present in the input.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

namespace Turn

open scoped MatrixOrder ComplexOrder

variable [NeZero d] [Nonempty α]
    {H : Fin N → Matrix α α ℂ} {c z : ℂ}
    {Z : Matrix (α × Fin d) (α × Fin d) ℂ} {R : Gate α d} {P : Obs d n}
    {δ ε : ℝ}

theorem flow_averaged (h : LinearGate V H c (fun i : Fin n => thA i Z))
    (hp : 0 ≤ P) (hn : ntr P = 1) (hs : Block.SpinInvariant V P)
    (hg : Valid R.R) (hz : Zᴴ = -Z) (hu : ‖z‖ = 1) (hδ : 0 ≤ δ)
    (hd : ‖R.R - z • flow Z 1‖ ≤ δ) (hε : 0 ≤ ε)
    (hc : ∀ a b, ‖adM (H a) (H b)‖ ≤ ε) :
    Averaged R P (meanLoss V n δ ε) := by
  intro γ _ _ _ X
  rw [← through_eq,← contract_eB2]
  refine ((h.lift γ).path_mean hp hn hs (fun i => lift_valid (valid_vertex hg i))
    ?_ hu (fun i => lift_flow (embed_flow hd i)) hε (lift_comm hc)
    (fun _ => commute_eB2 X _)).trans
    (mul_le_mul_of_nonneg_left (norm_eB2 _ _) (meanLoss_nonneg V n hδ hε))
  intro i
  rw [← eA2_conjTranspose,skew_vertex hz,map_neg]

end Turn
end Kpz.ThermalCurrent
