import Kpz.ThermalRegister.CutFixed

/-!
# Fixed endpoints for a stack of identical gates

Each endpoint of a combined train is obtained by the same local
formula on every interval, so its site support does not grow with
the number of registers.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport.Train

variable {d n k l s : ℕ} {α γ δ : Type} [Fintype α] [DecidableEq α]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {R : Gate α d} {S : Gate γ d} {ε β : ℝ}

variable [NeZero d] [Nonempty α] {η : Bond d} {T : Train η R}

theorem FixedEnds.stackTrain (h : T.FixedEnds) (j : ℕ) : (T.stackTrain j).FixedEnds := by
  induction j with
  | zero => exact fixed_unit _
  | succ j ih => exact h.combine ih

end Kpz.ThermalTransport.Train
