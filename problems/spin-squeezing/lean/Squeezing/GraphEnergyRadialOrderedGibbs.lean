module

public import Squeezing.GraphEnergyRadialOrderedStatic
public import Squeezing.GraphEnergyRadialShortLimits

@[expose] public section

/-!
# The charge and energy moments of the graph Gibbs frame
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

structure GibbsWindow (f : (system J Jz P).Frame) (β m c τ K t : ℝ) : Prop
    extends OrderedSpectrum P (β*J/2) (β*Jz/2) m c τ K t f.B (score f β) where
  inverse : 0 < β
  longitudinal : 0 ≤ Jz
  stronger : Jz < J

def windowRate (K c τ t : ℝ) := orderedBudget K c τ * Real.sqrt t

namespace GibbsWindow
variable (h : GibbsWindow f β m c τ K t)
include h

theorem one : 1 ≤ windowRate K c τ t := h.budget_one

theorem rate_pos : 0 < windowRate K c τ t := zero_lt_one.trans_le h.one

theorem pressure_bound :
    N*pressure (β*J/2) m + Real.log (Real.sqrt N) + orderedPrice K c τ t + 1 ≤
      ProductEnergy.logZ (xxz 0 J Jz P) β + windowRate K c τ t := by
  have hn := h.size
  have hp := Volume.pressure_all (Jz:=Jz) h.regular h.large (Or.inl h.phase)
  rw [Volume.width,max_eq_right (sub_nonpos.mpr h.super),add_zero,inv_inv] at hp
  have hb := h.budget_sources
  rw [orderedLoss] at hb
  rw [windowRate]
  linarith only [hp,hb]

theorem charge_tail :
    ∑ i, f.prob β i * Real.exp (τ * charge f i^2) ≤ Real.exp (orderedLoss K c τ t) := by
  let _ := f.inhabited
  have he := h.toOrderedSpectrum.source_trace (z_symm _) h.toOrderedSpectrum.axial_cap
  have hh (i : f.ι) : expval (component Z (uniform N)) (f.B i) = charge f i^2 :=
    level_expval _ _ _ (f.B.norm_eq_one i) (charge_square f i)
  simp only [←score_law f β,QuarticThermal.Distance.law,boltzmann,neg_neg,one_mul,
    div_mul_eq_mul_div,←Finset.sum_div,←Real.exp_add]
  rw [div_le_iff₀ (partition_pos _ _)]
  simpa only [hh] using he

theorem charge_fourth : Gaussian.moment f β 4 ≤ windowRate K c τ t := by
  have he := orderedMoment (f.prob β) (fun i => τ*charge f i^2) (fun i => (f.prob_pos β i).le)
    (f.prob_sum β) h.distance (K:=K) (c:=c) (τ:=τ) (by
      simp only [abs_of_nonneg (mul_nonneg h.margin.le (sq_nonneg _))]
      exact h.charge_tail.trans (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num))) 2
  simp only [sq_abs,mul_pow,←pow_mul,mul_left_comm (f.prob β _) (τ^2),←Finset.mul_sum] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h.budget.2.2.2.2 (Real.sqrt_nonneg t))
  rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos h.margin),mul_comm]
  exact he

theorem energy_fourth :
    ∑ i, f.prob β i * energy f β J m i ^ 4 ≤ windowRate K c τ t := by
  let _ := f.inhabited
  have hh := h.toOrderedSpectrum.energy_moment 4
  have he (y : ℝ) : |y|^4 = y^4 := by
    rw [show 4 = 2*2 from rfl,pow_mul,pow_mul,sq_abs]
  simp only [score_law,he] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right h.budget.2.2.2.1 (Real.sqrt_nonneg _))

theorem characteristic_bound (z s : ℝ) :
    ‖jointChar f β J m z s - (gaussian (β*J/2) m z:ℂ) *
      Gaussian.characteristic (system J Jz P).H (system J Jz P).Q β s‖ ≤
      2 * fourierCost (β*J/2) (β*Jz/2) m c z * (step N * windowRate K c τ t) := by
  let _ := f.inhabited
  exact h.toOrderedSpectrum.normal.joint_bound f z s


end GibbsWindow

end Squeezing.GraphEnergy.Radial
