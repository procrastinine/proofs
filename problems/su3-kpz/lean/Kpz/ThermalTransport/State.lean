import Kpz.ThermalTransport.Exponential
import Kpz.ThermalState.Bulk

/-!
# The open-chain thermal state

The finite chain estimates supply all hypotheses of the static Gibbs
construction at each fixed real inverse temperature.
-/

noncomputable section

open Kpz.Setting Kpz.ThermalState

namespace Kpz.ThermalTransport.GibbsLimit

variable {d : ℕ} [NeZero d]

/-- The equilibrium state at an arbitrary real inverse temperature. -/
def canonical (η : Bond d) (β : ℝ) : GibbsLimit η β :=
  of_converges η β (exists_connected_limit η β)

end Kpz.ThermalTransport.GibbsLimit

