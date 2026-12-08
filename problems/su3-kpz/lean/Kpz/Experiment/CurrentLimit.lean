import Kpz.Transport.CutIdentity
import Kpz.Setting.OpenChain

/-! The integrated current of the open chains `[1 - n, n]` converges to `N_t`: the swap-bond case
of `Kpz.Setting.Bond.tendsto_frameTransfer`. -/
noncomputable section
open Filter Matrix MeasureTheory
open scoped Topology
namespace Kpz.Experiment

open Kpz.Rows Kpz.Setting Kpz.Transport
variable {d : ℕ} [NeZero d]

theorem tendsto_integrated_bond_current (q : Matrix (Fin d) (Fin d) ℂ) (t : ℝ) :
    Tendsto (fun n : ℕ => ∫ u in (0:ℝ)..t, UΛ (1-(n:ℤ)) (2*n) u (jv q 0))
      atTop (𝓝 (Nt q t)) := by
  have h := (swapBond d).tendsto_frameTransfer (q := q) t
  simp only [Bond.frameTransfer, Bond.Nt, jv_swap] at h
  exact h

end Kpz.Experiment
