import Kpz.Experiment.MeasurementCharge
import Kpz.Experiment.FiniteChain

noncomputable section
open Matrix Finset
open scoped Matrix.Norms.Operator
namespace Kpz.Experiment

open Kpz.CurrentBound Kpz.Rows.Finite Kpz.Setting
open Kpz.Lax
variable {d L : ℕ} [NeZero d]

theorem prefix_full (q : Matrix (Fin d) (Fin d) ℂ) :
    prefixCharge q L L = ∑ i : Fin L, loc i q := by
  rw [Finset.sum_fin_eq_sum_range]
  rfl

/-- The total charge of the open chain commutes with its Hamiltonian: the swap-bond case of
`Kpz.Setting.Bond.HZ_comm_total`. -/
theorem totalCharge_commutes (q : Matrix (Fin d) (Fin d) ℂ) :
    Commute (prefixCharge q L L) (HI d L) := by
  rw [prefix_full, ← HZ_swap 0 L]
  exact ((swapBond d).HZ_comm_total (swap_conserves q) 0 L).symm

end Kpz.Experiment
