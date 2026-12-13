module

public import Squeezing.GraphEnergyRadialOrderedSources
public import Squeezing.GraphEnergyRadialRadius
public import Squeezing.GraphEnergyVolumeUniform

@[expose] public section

/-!
# A pressure estimate for the actual ordered Gibbs spectrum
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

structure OrderedSpectrum (P : Mat N) (u v m c τ K t : ℝ)
    (B : OrthonormalBasis ι ℂ (Space N)) (g : ι → ℝ) : Prop
    extends OrderedWindow P u v m c τ K t where
  large : 2 ≤ N
  eigen : ∀ i, coupling P u v (B i) = (g i:ℂ) • B i

def orderedLoss (K c τ t : ℝ) := orderedPrice K c τ t + Volume.pressureCost (1/4)

namespace OrderedSpectrum
variable [Nonempty ι] (h : OrderedSpectrum P u v m c τ K t B g)
include h

theorem floor :
    Real.exp (N*pressure u m + Real.log (Real.sqrt N) - Volume.pressureCost (1/4)) ≤
      partition g (-1) := by
  have hp : Phase (2*u/2) m := by
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0)]
    exact Or.inl h.phase
  have hh := Volume.pressure_all (Jz:=v) h.regular h.large hp
  have he : ProductEnergy.logZ (xxz 0 u v P) 2 = ProductEnergy.logZ (coupling P u v) (-1) := by
    have hc := MeanField.score_eq P u v 2
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0),mul_div_cancel_left₀ _ (by norm_num :
      (2:ℝ)≠0)] at hc
    rw [ProductEnergy.logZ,ProductEnergy.logZ,hc]
    push_cast
    simp
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ)≠0),Volume.width,
    max_eq_right (sub_nonpos.mpr h.super),add_zero,inv_inv,he,ProductEnergy.logZ_eq h.eigen] at hh
  exact (Real.le_log_iff_exp_le (partition_pos g (-1))).mp hh

theorem source_trace {T : Op N} (ht : T.toLinearMap.IsSymmetric)
    (hc : Capped (coupling P u v + (s:ℂ) • T)
      (N*pressure u m + Real.log (Real.sqrt N) + orderedPrice K c τ t)) :
    ∑ i, Real.exp (g i + s * expval T (B i)) ≤ Real.exp (orderedLoss K c τ t) * partition g (-1) := by
  have he := hc.trace ((generator_sym _ _ _).add (scalar_symmetric ht s)) B
  simp only [form_add,expval_rsmul,level_expval _ _ _ (B.norm_eq_one _) (h.eigen _)] at he
  refine he.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h.floor (Real.exp_pos _).le))
  rw [←Real.exp_add,orderedLoss]
  congr 1
  ring

theorem energy_trace (hξ : |ξ| ≤ step N) :
    ∑ i, Real.exp (g i + ξ*(g i/u-N*m^2)) ≤ Real.exp (orderedLoss K c τ t) * partition g (-1) := by
  have hu := h.phase.positive
  have he := (h.tilted hξ).trace (generator_sym _ _ _) B
  rw [show u+ξ = (1+ξ/u)*u by field_simp, coupling_scale] at he
  simp only [expval_rsmul,level_expval _ _ _ (B.norm_eq_one _) (h.eigen _)] at he
  have hh (i) : g i + ξ*(g i/u-N*m^2) = -(N*ξ*m^2)+(1+ξ/u)*g i := by ring
  simp only [hh,Real.exp_add,←Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le).trans
    (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h.floor (Real.exp_pos _).le))
  rw [←Real.exp_add,←Real.exp_add,orderedLoss]
  congr 1
  ring

theorem energy_tail :
    ∑ i, law g (-1) i * Real.exp |yCoord N u m (g i)| ≤ 2 * Real.exp (orderedLoss K c τ t) := by
  have hp : |step N| ≤ step N := (abs_of_pos (step_pos h.size)).le
  have hn : |-step N| ≤ step N := by rw [abs_neg]; exact hp
  have he (i : ι) :
      Real.exp (g i + |yCoord N u m (g i)|) ≤
      Real.exp (g i+step N*(g i/u-N*m^2))+Real.exp (g i + -step N*(g i/u-N*m^2)) := by
    rw [point_eq h.size]
    rcases le_total 0 (step N*(g i/u-N*m^2)) with ha|ha
    · rw [abs_of_nonneg ha]
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    · rw [abs_of_nonpos ha,neg_mul]
      exact le_add_of_nonneg_left (Real.exp_pos _).le
  have hh := Finset.sum_le_sum (s:=Finset.univ) fun i _ => he i
  rw [Finset.sum_add_distrib] at hh
  simp only [QuarticThermal.Distance.law,boltzmann,neg_neg,one_mul,div_mul_eq_mul_div,←Finset.sum_div,←Real.exp_add]
  rw [div_le_iff₀ (partition_pos _ _)]
  exact (hh.trans (add_le_add (h.energy_trace hp) (h.energy_trace hn))).trans_eq (by ring)


end OrderedSpectrum

end Squeezing.GraphEnergy.Radial
