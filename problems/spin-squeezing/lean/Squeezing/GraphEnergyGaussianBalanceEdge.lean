module

public import Squeezing.GraphEnergyGaussianBalanceDifference

@[expose] public section

/-!
# The discrete Gaussian moment identity on one edge

Subtracting adjacent values of the weighted backward-shifted monomial
gives the Gaussian integration-by-parts expression and a remainder
bounded by the squared lattice spacing.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian.Balance
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

open Finset
variable {N k : ℕ} {θ K r z D : ℝ}


def localCost (θ : ℝ) (k : ℕ) := polyPrice k + ((1+Real.exp θ)*θ^2+θ/2)

theorem localCost_nonneg (ht : 0 < θ) (k : ℕ) : 0 ≤ localCost θ k := by
  have hv := polyPrice_nonneg k
  unfold localCost
  positivity

theorem derivative_estimate {x δ p q : ℝ} (hδ : 0 < δ) (hu : δ ≤ 1)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (ht : 0 < θ)
    (he : q = p*Real.exp (-argument θ x δ)) (hb : q ≤ Real.exp θ*p) (k : ℕ) :
    |q*x^(k+1)-p*(x-δ)^(k+1)-δ*p*(((k:ℝ)+1)*x^k-θ*x^(k+2))| ≤
      localCost θ k*δ^2*(p*(growth x^(k+3))^2) := by
  have hx := growth_one x
  have h₀ : growth x^k ≤ (growth x^(k+3))^2 := by
    rw [←pow_mul]
    exact pow_le_pow_right₀ hx (by omega)
  have h₁ : growth x^2 * |x|^(k+1) ≤ (growth x^(k+3))^2 := by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (growth_abs x) (k+1))
      (sq_nonneg _)).trans
    rw [←pow_add,←pow_mul]
    exact pow_le_pow_right₀ hx (by omega)
  have hr : q*x^(k+1)-p*(x-δ)^(k+1)-δ*p*(((k:ℝ)+1)*x^k-θ*x^(k+2)) =
      p*(x^(k+1)-(x-δ)^(k+1)-δ*((k:ℝ)+1)*x^k) + (θ*δ*x*p-(p-q))*x^(k+1) := by ring
  rw [hr]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul (θ*δ*x*p-(p-q)),abs_of_nonneg hp,abs_pow]
  have hd := mul_le_mul_of_nonneg_left (backward (x:=x) hδ hu k) hp
  have hg := mul_le_mul_of_nonneg_right (weight_forward hδ hu hp hq ht he hb)
    (pow_nonneg (abs_nonneg x) (k+1))
  have hp' := polyPrice_nonneg k
  have h₂ := mul_le_mul_of_nonneg_left h₀ (by positivity : 0 ≤ p*(polyPrice k*δ^2))
  have h₃ := mul_le_mul_of_nonneg_left h₁
    (by positivity : 0 ≤ ((1+Real.exp θ)*θ^2+θ/2)*δ^2*p)
  unfold localCost
  linarith only [hd,hg,h₂,h₃]

theorem probability_ratio (N : ℕ) (θ : ℝ) (i : ℕ) :
    probability N θ (i+1) =
      probability N θ i * Real.exp (-argument θ (coordinate N i) (step N)) := by
  have he : argument θ (coordinate N i) (step N) = θ/N*(site N i+1/2) := by
    rw [argument,coordinate,show step N*site N i+step N/2 = step N*(site N i+1/2) by ring,
      mul_assoc θ,←mul_assoc (step N),←sq,step_sq]
    ring
  have hp (j : ℕ) : probability N θ j =
      weight N θ (site N j) / length N (amplitude N θ)^2 := by
    rw [probability,gaussian,div_pow]
    rfl
  rw [he,hp,hp,site_next,weight_recursion N θ (site N i),Real.exp_neg]
  field_simp

theorem probability_move (hn : 0 < N) (ht : 0 < θ) (i : ℕ) :
    probability N θ (i+1) ≤ Real.exp θ * probability N θ i := by
  rw [probability_ratio,mul_comm (probability N θ i)]
  apply mul_le_mul_of_nonneg_right _ (probability_nonneg _ _ _)
  apply Real.exp_le_exp.mpr
  have hs : -(N:ℝ)/2 ≤ site N i := by
    rw [site]
    linarith [Nat.cast_nonneg (α:=ℝ) i]
  have hh := step_normal hn
  rw [argument,coordinate]
  have hp := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ θ * step N ^2)
  linarith only [hp,congrArg (θ * ·) hh,ht,mul_nonneg ht.le (sq_nonneg (step N))]


end Squeezing.GraphEnergy.Gaussian.Balance
