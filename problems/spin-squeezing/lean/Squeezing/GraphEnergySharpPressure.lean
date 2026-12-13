module

public import Squeezing.GraphEnergySharpDirectional

@[expose] public section

/-!
# A pressure estimate with logarithmic dependence on the stiffnesses

Every spatial mode is measured three times, once along each coordinate
axis. Gaussian outcome weights, absorbed by the affine tests, control
the pressure even for arbitrarily small or zero classical stiffness.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Sharp
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

variable {N : ℕ} {ι : Type} [Fintype ι] {G : Op N}
  {v : ι → Fin N → ℝ} {k : ι → ℝ} {L D M q : ℝ}

theorem Envelope.capped (h : Envelope G v k D q) (hv : Frame v L) (hn : 0 < N)
    (hk : ∀ i, 0 ≤ k i ∧ k i ≤ 1) (hD : 1 ≤ D) (hl : 0 ≤ L)
    (hg : G.toLinearMap.IsSymmetric) (hc : Cost G M) :
    Capped G (q + (18 + 3*M + (32*L+7)*D)*Fintype.card ι +
      3/2 * ∑ i, -Real.log (max (k i) (N:ℝ)⁻¹)) := by
  have hh : Directional G v k k D q := h
  intro σ d
  linarith only [hh.capped hv hn hk hk hD hl hg hc σ d]

end Squeezing.GraphEnergy.Sharp
