import Kpz.ThermalFlow.FreeExterior
import Kpz.ThermalTransport.CurrentMean
import Kpz.ThermalTransport.Averaging

/-!
# A physical row with quantitative local scattering

Only the gate of a single row is needed to state the two scattering
estimates. Different auxiliary spaces are allowed at every spin.
-/

noncomputable section
open Filter Kpz.Setting Kpz.Rows Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open Kpz.ThermalState Kpz.ThermalCurrent Kpz.Yangian
open scoped Topology

namespace Kpz.ThermalTransport.GibbsLimit.PhysicalCut

variable {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {g : GibbsLimit η β}
    {q : One d}

/-- The physical action is identified by convergence of the actual
free sweeps. The inside and outside estimates can have different
powers and constants. -/
def BlockRow (H : g.PhysicalCut q) (B C D θ : ℝ) (p e s : ℕ) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (_ : Nonempty α)
    (R : Gate α d) (T : Train η R),
    CurrentSymmetry η q R ∧
    (∀ a, Tendsto (fun n => g.form.embed (finiteSweep R a n)) atTop
      (𝓝 (H.T (g.form.embed a)))) ∧
    T.B * s ≤ B ∧ InsideBound η β q R s C θ p ∧ Exterior η β q R s D e

end Kpz.ThermalTransport.GibbsLimit.PhysicalCut
