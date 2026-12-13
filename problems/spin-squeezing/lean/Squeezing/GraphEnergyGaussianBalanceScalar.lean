module

public import Squeezing.GraphEnergyGaussianRotorSpectrum

@[expose] public section

/-!
# A Gibbs ratio with the charge increment removed

An energy difference between two adjacent charge sectors contains the
deterministic cost of adding one unit of charge. Subtracting this cost
before bounding the difference of Gibbs square roots leaves only the
fluctuating part of the energy difference.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian.Balance
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

variable {β D : ℝ}


theorem ratio_square {p q t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : p = q * Real.exp t) : (p-q)^2 ≤ t^2 * (p^2+q^2) := by
  have hlo : t*q ≤ p-q := by
    rw [h]
    linear_combination q * Real.add_one_le_exp t
  have hhi : p-q ≤ t*p := by
    have h' : q = p * Real.exp (-t) := by
      rw [h,mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
    rw [h']
    linear_combination p * Real.add_one_le_exp (-t)
  rcases le_total q p with le|le
  · apply (pow_le_pow_left₀ (sub_nonneg.mpr le) hhi 2).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
  rw [←neg_sq (p-q)]
  apply (pow_le_pow_left₀ (neg_nonneg.mpr (sub_nonpos.mpr le)) (neg_le_neg hlo) 2).trans
  rw [neg_sq,mul_pow]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)

def price (β D : ℝ) := (β/2)*Real.exp (β*D/2)

theorem ratio_tilted {p q x d : ℝ} (hβ : 0 ≤ β) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : p = q*Real.exp (β*x)) (hD : 0 ≤ D) (hd : d ≤ D) :
    (Real.sqrt p-Real.sqrt q*Real.exp (β*d/2))^2 ≤
      price β D ^ 2 * ((p+q)*(x-d)^2) := by
  have he : Real.sqrt p = Real.sqrt q*Real.exp (β*d/2)*Real.exp (β/2*(x-d)) := by
    rw [h,Real.sqrt_mul hq,←Real.exp_half,mul_assoc,←Real.exp_add]
    congr 2
    ring
  apply (ratio_square (Real.sqrt_nonneg _) (by positivity) he).trans
  rw [Real.sq_sqrt hp,mul_pow (Real.sqrt q),Real.sq_sqrt hq,mul_pow (β/2)]
  unfold price
  rw [mul_pow (β/2)]
  have h₁ : 1 ≤ Real.exp (β*D/2)^2 := one_le_pow₀ (Real.one_le_exp_iff.mpr (by positivity))
  have h₂ := pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd hβ) (by norm_num : (0:ℝ) ≤ 2))) 2
  have ht : p + q*Real.exp (β*d/2)^2 ≤ (p+q)*Real.exp (β*D/2)^2 := by
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right hp h₁) (mul_le_mul_of_nonneg_left h₂ hq)
  apply (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (β/2)^2 * (x-d)^2)).trans_eq
  ring


end Squeezing.GraphEnergy.Gaussian.Balance
