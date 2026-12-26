import Kpz.Transport.TimeAverage
import Kpz.ZeroMomentum.Row

/-!
# The second moment and the current measure of a chain with a conserved charge

For a Hermitian nearest-neighbour bond with a conserved traceless charge `q` and nonzero current,
the second moment `X₂(t) = Σ_x x² c_t(x)` is an integral of the current measure at zero wavevector.

`Bond.second_moment_eq` states that `X₂(t) = ∫ κ_t dI_0` for every `t`. With `kernel_average` this
gives lower bounds for time averages of `X₂` from lower bounds for `I_0` at low frequency.
-/

noncomputable section

open Filter Topology Matrix MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace Kpz.Setting.Bond

open Kpz Kpz.CurrentBound Kpz.Fibre Kpz.ZeroMomentum Kpz.Transport

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ} (η : Bond d)

theorem second_moment_eq (hc : η.Conserves q) (hqH : qᴴ = q) (hq0 : q ≠ 0) (hq : trace q = 0)
    (hι : 0 < η.iota q) (t : ℝ) :
    ∑' x : ℤ, (x : ℝ) ^ 2 * η.ct q t x = ∫ ω, kernT t ω ∂(η.Ik q 0) :=
  (η.chainData hc hqH hq0 hq).second_eq t
    (((η.continuous_integral_Ik hc hqH hq0 hι (kernB t)).tendsto 0).mono_left nhdsWithin_le_nhds)

end Kpz.Setting.Bond
