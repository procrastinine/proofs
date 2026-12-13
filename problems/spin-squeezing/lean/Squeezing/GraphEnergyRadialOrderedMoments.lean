module

public import Squeezing.GraphEnergyRadialOrderedSpectrum
public import Squeezing.GraphEnergyRadialSpinLaw

@[expose] public section

/-!
# Polynomial moments from the pressure estimate on the ordered side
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

def sourceCost (K c τ : ℝ) := |orderedLoss K c τ 1| + Real.log 2 + 3

def fieldCost (K c τ : ℝ) := sourceCost K c τ * (1+3/width 2 c + 1/τ)

def momentCost (K c τ : ℝ) (k : ℕ) :=
  Real.sqrt ((Nat.factorial (2*k):ℝ) * (2*Real.exp (orderedLoss K c τ 1)))

def orderedBudget (K c τ : ℝ) :=
  1 + |K| + fieldCost K c τ + momentCost K c τ 2 + momentCost K c τ 4 +
    momentCost K c τ 2 / τ^2

theorem sourceCost_pos (K c τ : ℝ) : 0 < sourceCost K c τ := by
  unfold sourceCost
  have ht := Real.log_pos (by norm_num : (1:ℝ)<2)
  positivity

theorem sourceCost_le {K c τ t : ℝ} (ht : 1 ≤ t) :
    1 + orderedLoss K c τ t + Real.log 2 ≤ sourceCost K c τ * Real.sqrt t := by
  have ht' := zero_lt_one.trans_le ht
  have hz : 1 ≤ Real.sqrt t := Real.one_le_sqrt.mpr ht
  have hh : Real.log t ≤ 2*Real.sqrt t := by
    have he := Real.log_le_sub_one_of_pos (Real.sqrt_pos_of_pos ht')
    rw [Real.log_sqrt ht'.le] at he
    linarith only [he]
  have hk : orderedLoss K c τ t = orderedLoss K c τ 1 + Real.log t := by
    rw [orderedLoss,orderedLoss,orderedPrice,orderedPrice,Real.log_one]
    ring
  rw [hk,sourceCost]
  have hl := Real.log_nonneg (by norm_num : (1:ℝ)≤2)
  linarith only [hh,hz,le_abs_self (orderedLoss K c τ 1),
    le_mul_of_one_le_right (abs_nonneg (orderedLoss K c τ 1)) hz,
    le_mul_of_one_le_right hl hz]

theorem orderedMoment (p x : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (ht : 1 ≤ t) (he : ∑ i, p i * Real.exp |x i| ≤ 2 * Real.exp (orderedLoss K c τ t))
    (k : ℕ) :
    ∑ i, p i * |x i|^k ≤ momentCost K c τ k * Real.sqrt t := by
  have ht' := zero_lt_one.trans_le ht
  have hh := weighted_abs_sq p (fun i => |x i|^k) hp hs
  simp only [abs_pow,abs_abs,←pow_mul,mul_comm k 2] at hh
  apply le_of_sq_le_sq _ (by unfold momentCost; positivity)
  refine hh.trans ?_
  have h₁ (i) : |x i|^(2*k) ≤ (Nat.factorial (2*k):ℝ) * Real.exp |x i| := by
    rw [mul_comm _ (Real.exp _)]
    exact (div_le_iff₀ (by positivity : (0:ℝ)<Nat.factorial (2*k))).mp
      (Real.pow_div_factorial_le_exp |x i| (abs_nonneg _) (2*k))
  have h₂ := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (h₁ i) (hp i)
  simp only [mul_left_comm (p _) (Nat.factorial (2*k):ℝ),←Finset.mul_sum] at h₂
  refine (h₂.trans (mul_le_mul_of_nonneg_left he (by positivity))).trans_eq ?_
  have hk : orderedLoss K c τ t = orderedLoss K c τ 1 + Real.log t := by
    rw [orderedLoss,orderedLoss,orderedPrice,orderedPrice,Real.log_one]
    ring
  rw [momentCost,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt ht'.le,
    hk,Real.exp_add,Real.exp_log ht']
  ring

namespace OrderedWindow
variable (h : OrderedWindow P u v m c τ K t)
include h

theorem parts :
    1 + |K| + fieldCost K c τ + momentCost K c τ 2 + momentCost K c τ 4 +
        momentCost K c τ 2 / τ^2 = orderedBudget K c τ ∧
      0 ≤ fieldCost K c τ ∧ 0 ≤ momentCost K c τ 2 ∧ 0 ≤ momentCost K c τ 4 ∧
      0 ≤ momentCost K c τ 2 / τ^2 := by
  have hw := width_pos (by norm_num : (0:ℝ)<2) h.stiffness
  have hs := sourceCost_pos K c τ
  have ht := h.margin
  exact ⟨rfl,by unfold fieldCost; positivity,Real.sqrt_nonneg _,Real.sqrt_nonneg _,
    div_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)⟩

theorem budget :
    1+frob P ≤ orderedBudget K c τ * Real.sqrt t ∧
      fieldCost K c τ ≤ orderedBudget K c τ ∧
      momentCost K c τ 2 ≤ orderedBudget K c τ ∧
      momentCost K c τ 4 ≤ orderedBudget K c τ ∧
      momentCost K c τ 2 / τ^2 ≤ orderedBudget K c τ := by
  obtain ⟨he,h₁,h₂,h₃,h₄⟩ := h.parts
  have hb : 0 ≤ orderedBudget K c τ := by linarith only [he,h₁,h₂,h₃,h₄,abs_nonneg K]
  refine ⟨le_trans ?_ (le_mul_of_one_le_right hb (Real.one_le_sqrt.mpr h.distance)),?_,?_,?_,?_⟩ <;>
    linarith only [he,h₁,h₂,h₃,h₄,abs_nonneg K,h.bounded,le_abs_self K]

theorem budget_one : 1 ≤ orderedBudget K c τ * Real.sqrt t :=
  (le_add_of_nonneg_right (frob_nonneg _)).trans h.budget.1

theorem budget_sources : 1 + orderedLoss K c τ t ≤ orderedBudget K c τ * Real.sqrt t := by
  have hw := width_pos (by norm_num : (0:ℝ)<2) h.stiffness
  have ht := h.margin
  have he : sourceCost K c τ ≤ fieldCost K c τ :=
    le_mul_of_one_le_right (sourceCost_pos _ _ _).le
      (le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity))
  exact (le_add_of_nonneg_right (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))).trans
    ((sourceCost_le h.distance).trans (mul_le_mul_of_nonneg_right
      (he.trans h.budget.2.1) (Real.sqrt_nonneg _)))

end OrderedWindow

namespace OrderedSpectrum
variable [Nonempty ι] (h : OrderedSpectrum P u v m c τ K t B g)
include h

theorem energy_moment (k : ℕ) :
    ∑ i, law g (-1) i * |yCoord N u m (g i)|^k ≤ momentCost K c τ k * Real.sqrt t :=
  orderedMoment _ _ (fun _ => (law_pos _ _ _).le) (sum_law _ _) h.distance h.energy_tail k


end OrderedSpectrum

end Squeezing.GraphEnergy.Radial
