import Kpz.ThermalVertex.Application

/-!
# Current overlap for thermal chains with two-eigenvalue scattering

The estimates for a marked bond, the renewal equation and the physical
cut refer to the same infinite-volume observable. The auxiliary size
may be sent to infinity after fixing the equilibrium state.
-/


noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}

open Filter Topology Kpz.ThermalState.Block Kpz.ThermalTransport

variable [NeZero d] {η : Bond d} {β σ : ℝ}
  {S : Kpz.LaxFamily.Setting N d} {ι : ℕ → Type} [∀ j, Fintype (ι j)]
  [∀ j, DecidableEq (ι j)] [∀ j, Nonempty (ι j)] {F : LaxData S ι}
  {v y : Fin N → ℝ} {q : One d}


/-- The test may be verified in a direction different from the
observed one. The multiplier is the susceptibility integral, with
its actual sign. -/
theorem lax_responses (g : GibbsLimit η β) (he : η.h = toCfg S.h)
    (hy : y ≠ 0) (ht : Test S.V S.h σ (S.V.act y)) (hv : S.V.act v ≠ 0)
    (hx : F.κX ≠ 0) (h₁ : F.R1) (h₂ : F.R2) (h₅ : F.R5) (h₈ : F.R8) :
    g.PhysicalResponses (S.V.act v) (weight η (S.V.act v) σ β) := by
  obtain ⟨B,hB,hR⟩ := Kpz.ThermalVertex.lax_rows β he hv hx h₁ h₂ h₅ h₈
  exact Kpz.ThermalVertex.physicalResponses g F.aux he S.h_inv hy ht hv hB hR

end Kpz.ThermalCurrent
