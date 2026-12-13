module

public import Squeezing.GraphEnergyRadialPressure
public import Squeezing.GraphEnergySharpWindowCap
public import Squeezing.DiffuseStability

@[expose] public section

/-!
# An ordered layer at distance t times the fluctuation scale from the transition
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

/-- On the ordered side, t measures the distance above the transition
in units of the inverse square root of the number of sites. -/
structure OrderedWindow (P : Mat N) (u v m c τ K t : ℝ) : Prop where
  regular : Regular P 0
  gap : Gap P c
  size : 0 < N
  stiffness : 0 < c
  bounded : frob P ≤ K
  phase : Ordered u m
  nonneg : 0 ≤ v
  axial : v + 2*τ ≤ 2
  margin : 0 < τ
  small : step N ≤ τ
  range : u + 2*step N ≤ 3
  distance : 1 ≤ t
  scaling : u-2 = t*step N

def orderedPrice (K c τ t : ℝ) :=
  1 + 4*tiltCost 3 + multiplier 3 (width 2 c)*(1+K) + Real.log t - Real.log τ/2

namespace OrderedWindow
variable (h : OrderedWindow P u v m c τ K t)
include h

theorem super : 2 ≤ u := ((Phase.ordered_iff (Or.inl h.phase)).mp h.phase.radius).le

theorem easy : v < u := by linarith only [h.axial,h.margin,h.super]

theorem margin_le : τ ≤ 1 := by linarith only [h.axial,h.nonneg]

theorem scale_pos : 0 < t := zero_lt_one.trans_le h.distance

theorem slack : 0 < step N / t ∧ step N / t ≤ step N :=
  ⟨div_pos (step_pos h.size) h.scale_pos,div_le_self (step_pos h.size).le h.distance⟩

theorem room (hξ : |ξ| ≤ step N) : 2 ≤ u+ξ+step N/t ∧ u+ξ+step N/t ≤ 3 := by
  have hs := step_pos h.size
  have ht := h.scaling
  have hu := mul_le_mul_of_nonneg_right h.distance hs.le
  constructor <;> linarith only [ht,hu,(abs_le.mp hξ).1,(abs_le.mp hξ).2,
    h.slack.1,h.slack.2,h.range]

theorem radial_loss :
    (N:ℝ)*(step N/t)*m^2 ≤ 1 := by
  have hh := (phase_size (Or.inl h.phase) le_rfl).1
  rw [max_eq_right (sub_nonneg.mpr h.super),h.scaling] at hh
  have ht := h.scale_pos
  exact (mul_le_mul_of_nonneg_left hh (by have := step_pos h.size; positivity)).trans_eq
    (by rw [←step_normal h.size]; field_simp)

theorem tilt_loss (hξ : |ξ| ≤ step N) :
    (N:ℝ)*(ξ+step N/t)^2 ≤ 4 := by
  have hh : |ξ+step N/t| ≤ 2*step N := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos h.slack.1]
    linarith only [hξ,h.slack.2]
  have ht := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs,mul_pow] at ht
  exact (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg N)).trans_eq
    (by rw [mul_left_comm,step_normal h.size]; norm_num)

theorem pressure_adjust (hξ : |ξ| ≤ step N) :
    ∃ w q, Support w (u+ξ+step N/t) q ∧
      N*q + multiplier (u+ξ+step N/t) (width (u+ξ+step N/t) c)*(1+frob P) -
        Real.log (step N/t) - Real.log τ/2 ≤
      N*pressure u m + Real.log (Real.sqrt N) + orderedPrice K c τ t + N*ξ*m^2 := by
  have hs := step_pos h.size
  have ht := h.scale_pos
  obtain ⟨w,hw⟩ := stability (Or.inl h.phase) (by linarith only [h.range,hs] : u ≤ 3)
    (ξ+step N/t)
  rw [←add_assoc u ξ] at hw
  refine ⟨w,_,hw,?_⟩
  have hm := mul_le_mul (critical_multiplier h.stiffness (h.room hξ).1 (h.room hξ).2)
    (add_le_add_right h.bounded 1) (by have := frob_nonneg P; positivity)
    (by unfold Sharp.multiplier modeCost rowBound sizeFactor; positivity)
  rw [Real.log_div hs.ne' ht.ne',show Real.log (step N) = -Real.log (Real.sqrt N) by
    rw [step,Real.log_inv],orderedPrice]
  linarith only [hm,h.radial_loss,mul_le_mul_of_nonneg_left (h.tilt_loss hξ)
    (tiltCost_pos 3).le]

end OrderedWindow


end Squeezing.GraphEnergy.Radial
