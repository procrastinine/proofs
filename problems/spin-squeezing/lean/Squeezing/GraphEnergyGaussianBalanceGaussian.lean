module

public import Squeezing.GraphEnergyGaussianBalancePath

@[expose] public section

/-!
# Gaussian weights on either side of an integer center

For a center within half a lattice spacing of the origin the length
factor in the path estimate is controlled by a first difference of the
Gaussian weights. This gives a constant linear in the volume.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian.Balance
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

open Finset
variable {n N : ℕ} {C θ d : ℝ}


def bell (N : ℕ) (θ x : ℝ) := Real.exp (-(θ/N)*x^2/4)

def weight (N : ℕ) (θ x : ℝ) := bell N θ x ^ 2

def pathCost (N : ℕ) (θ : ℝ) := (N:ℝ) + N/θ

theorem bell_pos (N : ℕ) (θ x : ℝ) : 0 < bell N θ x := Real.exp_pos _

theorem weight_pos (N : ℕ) (θ x : ℝ) : 0 < weight N θ x := sq_pos_of_pos (bell_pos _ _ _)

theorem weight_neg (N : ℕ) (θ x : ℝ) : weight N θ (-x) = weight N θ x := by
  rw [weight,bell,neg_sq]
  rfl

theorem bell_recursion (N : ℕ) (θ x : ℝ) :
    bell N θ x = Real.exp (θ/N*(x+1/2)/2) * bell N θ (x+1) := by
  rw [bell,bell,←Real.exp_add]
  congr 1
  ring

theorem weight_recursion (N : ℕ) (θ x : ℝ) :
    weight N θ x = Real.exp (θ/N*(x+1/2)) * weight N θ (x+1) := by
  rw [weight,bell_recursion,mul_pow,sq (Real.exp _),←Real.exp_add,add_halves]
  rfl

theorem weight_drop (hn : 0 < N) (ht : 0 < θ)
    (hd : -(1/2) ≤ d) (i : ℕ) :
    (i:ℝ)*weight N θ (d+i+1) ≤
      ((N:ℝ)/θ)*(weight N θ (d+i)-weight N θ (d+i+1)) := by
  have he : (θ/N)*i+1 ≤ Real.exp (θ/N*(d+i+1/2)) :=
    le_trans (add_le_add_left (mul_le_mul_of_nonneg_left (by linarith : (i:ℝ) ≤ d+i+1/2)
      (by positivity : 0 ≤ θ/N)) 1) (Real.add_one_le_exp _)
  have hh := mul_le_mul_of_nonneg_right he (weight_pos N θ (d+i+1)).le
  rw [←weight_recursion,add_mul,one_mul,←le_sub_iff_add_le,mul_assoc] at hh
  have hp := mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (N:ℝ)/θ)
  rwa [←mul_assoc,div_mul_div_cancel₀ ht.ne',div_self (by positivity : (N:ℝ) ≠ 0),
    one_mul] at hp

theorem weight_le (hn : 0 < N) (ht : 0 < θ) (hd : -(1/2) ≤ d) (i : ℕ) :
    weight N θ (d+i+1) ≤ weight N θ (d+i) := by
  have hh := weight_drop hn ht hd i
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
    ((mul_nonneg (Nat.cast_nonneg _) (weight_pos _ _ _).le).trans hh) (by positivity))

theorem gaussian_path (hn : 0 < N) (ht : 0 < θ)
    (hd : -(1/2) ≤ d) (hm : n ≤ N) (v : ℕ → ℝ) :
    (∑ i ∈ range (n+1), weight N θ (d+i)*(v i-v 0)^2) ≤
      pathCost N θ * ∑ i ∈ range n, weight N θ (d+i+1)*(v (i+1)-v i)^2 := by
  have hp : 0 ≤ pathCost N θ := by unfold pathCost; positivity
  have hh (i : ℕ) (hi : i ≤ n) : (i:ℝ)*weight N θ (d+i) ≤
      pathCost N θ * (weight N θ (d+i)-weight N θ (d+↑(i+1))) := by
    rw [Nat.cast_add,Nat.cast_one,←add_assoc,pathCost]
    have h₁ := weight_drop hn ht hd i
    have h₂ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hi.trans hm) : (i:ℝ) ≤ N)
      (sub_nonneg.mpr (weight_le hn ht hd i))
    linarith only [h₁,h₂]
  simpa only [Nat.cast_add,Nat.cast_one,←add_assoc] using
    path (W:=fun i => weight N θ (d+i)) (fun _ => (weight_pos _ _ _).le) v hp hh


end Squeezing.GraphEnergy.Gaussian.Balance
