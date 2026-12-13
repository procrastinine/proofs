module

public import Squeezing.GraphEnergyRadialOrderedMass

@[expose] public section

/-!
# A finite Gaussian criterion for charge at the edge of the ordered phase
-/

noncomputable section
namespace Squeezing.GraphEnergy.Radial
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open Conjecture Exchange CollectiveTraces QuarticThermal QuarticThermal.Distance
open scoped InnerProductSpace

variable {N : ℕ} {ι : Type} [Fintype ι]

open MeanField Sharp
open HybridGibbs Mixed MixedNoise Velocity.Pointer ProductEnergy GraphDynamics
open Layer.Thermal (pressure Ordered)
variable {P : Mat N} {A : Single} {u v c m J Jz β t : ℝ}

open Gaussian (step step_pos)
variable {C K τ W R : ℝ}

open Gaussian (step_normal step_sq step_le)
open DiffuseSpin (stability phase_size tiltCost tiltCost_pos)
variable {a b e w r z q s κ ξ D : ℝ}

variable {B : OrthonormalBasis ι ℂ (Space N)} {g : ι → ℝ}

open Gaussian (charge system)
open RotationSpectrum (Magnet)

variable {f : (system J Jz P).Frame}

open Gaussian (Criteria Estimates charge_size row_one col_one col_row)

def gapPrice (J Jz β c : ℝ) := 16*(β*torquePrice J Jz β c)^2 + (β*(J-Jz))^2

def windowPrice (J Jz β c : ℝ) :=
  1 + |β*(J-Jz)| + |massPrice J Jz β c| + |gapPrice J Jz β c|

theorem windowPrice_continuous (J Jz c : ℝ) :
    Continuous (fun β => windowPrice J Jz β c) := by
  have ht : Continuous (fun β => torquePrice J Jz β c) := by
    unfold torquePrice WeightedTorque.coefficient WeightedTorque.multiplier
      WeightedTorque.baseline WeightedTorque.constant WeightedTorque.curvature
    fun_prop
  have hm : Continuous (fun β => massPrice J Jz β c) := by
    unfold massPrice diffPrice axisPrice
    fun_prop
  unfold windowPrice gapPrice
  fun_prop

def windowPrecision (K c τ t u : ℝ) := u^3 * (windowRate K c τ t / t)

namespace GibbsWindow
variable (h : GibbsWindow f β m c τ K t)
include h

theorem criteria : Criteria f β (β*(J-Jz)) m (windowRate K c τ t) (windowPrice J Jz β c) := by
  have ht : Gaussian.TorqueBound P J Jz β (torquePrice J Jz β c * windowRate K c τ t) :=
    h.torque_bounds
  have hk (x y z : ℝ) : let L := 1+|x|+|y|+|z|
      1 ≤ L ∧ x ≤ L ∧ y ≤ L ∧ z ≤ L := by
    dsimp only
    refine ⟨?_,?_,?_,?_⟩ <;>
      linarith only [abs_nonneg x,abs_nonneg y,abs_nonneg z,le_abs_self x,
        le_abs_self y,le_abs_self z]
  obtain ⟨h₀,h₁,h₂,h₃⟩ := hk (β*(J-Jz)) (massPrice J Jz β c) (gapPrice J Jz β c)
  refine ⟨h.size,h.one,h₀,(mul_pos h.inverse (sub_pos.mpr h.stronger)).le,h₁,
    charge_size f h.size,row_one f h.size,col_one f h.size,col_row f,?_,?_,?_⟩
  · exact (h.charge_fourth.trans h.rate_sq).trans (le_mul_of_one_le_left (sq_nonneg _) h₀)
  · exact h.mass_bound.trans (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _))
  exact (ht.gap_residual f h.size h.one).trans (mul_le_mul_of_nonneg_right h₃ (sq_nonneg _))

theorem precision :
    step N * windowRate K c τ t ≤ m^2 * windowPrecision K c τ t (β*J/2) := by
  have hh := (phase_size (Or.inl h.phase) le_rfl).2
  rw [max_eq_right (sub_nonneg.mpr h.super),h.scaling] at hh
  rw [windowPrecision,←mul_assoc,←mul_div_assoc,le_div_iff₀ h.scale_pos]
  linarith only [mul_le_mul_of_nonneg_right hh h.rate_pos.le]

theorem charge_estimates (he : windowPrecision K c τ t (β*J/2) ≤ 1)
    (hs : 2*Criteria.price (windowPrice J Jz β c) 1*windowPrecision K c τ t (β*J/2) ≤
      β*(J-Jz)) :
    Estimates (system J Jz P).H (system J Jz P).Q β (β*(J-Jz)) (windowPrice J Jz β c)
      (windowPrecision K c τ t (β*J/2)) :=
  h.criteria.estimates h.inverse (mul_pos h.inverse (sub_pos.mpr h.stronger)) h.phase.radius
    (by linarith only [(Phase.bounds (Or.inl h.phase)).2]) h.precision he hs


end GibbsWindow

end Squeezing.GraphEnergy.Radial
