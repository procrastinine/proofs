module

public import Squeezing.GraphEnergySharpXXZ
public import Squeezing.GraphEnergySharpUniformCost

@[expose] public section

/-!
# Pressure with a positive cost for the uniform mode

A positive cost κ for the spatially constant spin makes the pressure
overhead depend on log(1/κ). Only the single flat mode pays that price.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Sharp
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


variable {N : ℕ} {G : Op N} {g : Op N → ℝ}
  {L D M q u b F R E κ : ℝ}

def uniformMean (σ : Op N) : ℝ := total (fun A => mean σ (row A (flat N ())) ^ 2)

def fullOverhead (D M L E F b κ : ℝ) :=
  E + (18 + 3*M + (32*(1+L)+7)*D)*(1+128^2*F) +
    3/2*(-Real.log κ + 128^2*F*|Real.log b|)

theorem Estimate.uniform_cap (h : Estimate G g u D 1 R L E F)
    {δ : ℝ} (hc : Stability (fun σ => g σ + κ*uniformMean σ) u δ q)
    (hn : 0 < N) (hb : 0 < b) (hu : b ≤ 1) (hk : 0 < κ) (hk' : κ ≤ 1)
    (hδ : b*(1+L) ≤ δ) (hD : 1 ≤ D) (hl : 0 ≤ L) (hr : R ≤ D) (hm : 0 ≤ M)
    (hg : G.toLinearMap.IsSymmetric) (hcost : Cost G M) :
    Capped G (q + fullOverhead D M L E F b κ) := by
  have he : (fun σ : Op N => g σ + axialMean σ κ κ) = (fun σ => g σ + κ*uniformMean σ) := by
    funext σ
    rw [axialMean,uniformMean,total]
    ring
  have hs : Stability (fun σ => g σ + axialMean σ κ κ) u δ q := he.symm ▸ hc
  have hh := h.directional hs hn hb hu hδ hD hl hr hm hk hk' hk hk' hg hcost
  unfold fullOverhead
  intro σ d
  have hp := hh σ d
  unfold directionalCost at hp
  linarith only [hp]

end Squeezing.GraphEnergy.Sharp
