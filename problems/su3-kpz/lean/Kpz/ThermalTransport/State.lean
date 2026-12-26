import Kpz.ThermalTransport.Exponential
import Kpz.ThermalState.Bulk

/-!
# The open-chain thermal state

The finite chain estimates supply all hypotheses of the static Gibbs
construction at each fixed real inverse temperature.
-/

noncomputable section

open Kpz.Setting Kpz.ThermalState
open scoped Matrix

namespace Kpz.ThermalTransport.GibbsLimit

variable {d : ℕ} [NeZero d]

/-- The equilibrium state at an arbitrary real inverse temperature, with a conserved field on all sites. -/
def polar (η : Bond d) (β : ℝ) {f : Yangian.One d} (hf : η.Conserves f) (hh : fᴴ = f) : GibbsLimit η β f :=
  of_converges η β hf hh (exists_connected_limit η β hf hh)

/-- The equilibrium state at an arbitrary real inverse temperature. -/
def canonical (η : Bond d) (β : ℝ) : GibbsLimit η β :=
  polar η β (conserves_zero η) Matrix.conjTranspose_zero

end Kpz.ThermalTransport.GibbsLimit

