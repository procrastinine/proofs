module

public import Squeezing.GraphEnergyRadialOrderedApproach
public import Squeezing.GraphEnergyRadialSpinLimit

@[expose] public section

/-!
# Joint Gaussian limits throughout the ordered side of the critical crossover
-/

noncomputable section
namespace Squeezing.GraphEnergy.Radial
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open Conjecture Exchange CollectiveTraces QuarticThermal QuarticThermal.Distance
open scoped InnerProductSpace

variable {N : ℕ} {ι : Type} [Fintype ι]

open Gaussian (step step_pos step_normal step_le system charge)
open MeanField Sharp
open Layer.Thermal (Ordered)
open RotationSpectrum (Magnet Wave empirical empirical_integral normal normal_char)
open MeasureTheory ProbabilityTheory
variable {P : Mat N} {u v c m L J Jz β : ℝ} {w : Magnet N} {α : ℝ → ℝ}

open Filter
open scoped Topology
variable {n : ℕ → ℕ} {T : ∀ k, Mat (n k)} {r U W M E : ℕ → ℝ}

variable {K τ : ℝ} {H : ℕ → ℝ}

namespace OrderedApproach
variable (h : OrderedApproach T r M J Jz β c K)
include h

theorem joint_limit :
    Tendsto (fun k => jointLaw (system J Jz (T k)).frame (r k) J (M k))
      atTop (𝓝 (normalPair (3/8) (β*(J-Jz)))) := by
  let S (k : ℕ) := windowRate K c (edgeMargin β Jz) (edgeDistance (n k) (r k*J/2))
  have hr : Tendsto (fun k => step (n k) * S k / (r k*J/2-2)) atTop (𝓝 0) := by
    refine (rate_fraction K c (edgeMargin β Jz) h.distance).congr fun k => ?_
    change S k / ((r k*J/2-2) / step (n k)) = _
    rw [div_div_eq_mul_div,mul_comm]
  have hv : β*Jz/2 < 2 := by
    have ha := h.margin
    rw [edgeMargin] at ha
    linarith only [ha]
  have he := critical_precision h.parameter h.phase hr
  refine joint_limit_by h.stronger h.inverse h.charge_limit (critical_variance h.parameter h.phase)
    (by norm_num) (scaled_fourier_cost (by norm_num : (0:ℝ)<2) hv h.stiffness h.parameter
      ((h.temperature.mul_const Jz).div_const 2) he) ?_
  exact h.finite.mono fun _ hk => hk.characteristic_bound

theorem spin_limit :
    Tendsto (fun k => spinLaw (system J Jz (T k)).frame (r k) (M k))
      atTop (𝓝 (normalPair (3/8) (β*(J-Jz)))) :=
  spin_limit_of h.sites h.regular h.gap h.stiffness h.longitudinal h.stronger h.inverse
    h.temperature (h.phase.mono fun _ hk => Or.inl hk) (Gaussian.rate_tendsto h.sites h.frob_limit)
    h.joint_limit


end OrderedApproach

end Squeezing.GraphEnergy.Radial
