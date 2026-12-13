module

public import Squeezing.GraphEnergyVolume

@[expose] public section

/-!
# A planar grid and a summable test

A discrete difference of the logistic function dominates a constant
multiple of the Gaussian test. Summing the difference bounds the total
test weight uniformly in the record, regardless of the grid size.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Volume
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace
open Finset

variable {N : ℕ} {u v p x y r t s : ℝ}

def logistic (x : ℝ) := Real.exp x / (1+Real.exp x)
def lineCost := 4*Real.exp 2

theorem lineCost_pos : 0 < lineCost := by unfold lineCost; positivity

theorem logistic_step (x : ℝ) :
    Real.exp (-(x^2)) ≤ lineCost * (logistic (x+1)-logistic x) := by
  have h₁ : Real.exp (-(x^2)) ≤ Real.exp 2 * Real.exp x := by
    rw [←Real.exp_add,Real.exp_le_exp]
    nlinarith only [sq_nonneg (x+1/2)]
  have h₂ : Real.exp (-(x^2)) * Real.exp x ≤ Real.exp 2 * Real.exp x := by
    rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
    nlinarith only [sq_nonneg x]
  have h₃ : Real.exp (-(x^2)) * Real.exp (x+1) ≤ Real.exp 2 * Real.exp x := by
    rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
    nlinarith only [sq_nonneg x]
  have h₄ : Real.exp (-(x^2)) * Real.exp x * Real.exp (x+1) ≤
      Real.exp 2 * Real.exp x := by
    rw [←Real.exp_add,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
    nlinarith only [sq_nonneg (x-1/2)]
  have h₅ : 2*Real.exp x ≤ Real.exp (x+1) := by
    rw [Real.exp_add,mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only [Real.add_one_le_exp 1])
      (Real.exp_pos _).le
  rw [lineCost,logistic,logistic]
  field_simp
  linarith only [h₁,h₂,h₃,h₄,mul_le_mul_of_nonneg_left h₅ (Real.exp_pos 2).le]

theorem line_sum (M : ℕ) (t : ℝ) :
    (∑ i : Fin M, Real.exp (-((i.val-t)^2))) ≤ lineCost := by
  let f := fun i : ℕ => logistic (i-t)
  rw [Fin.sum_univ_eq_sum_range (fun i => Real.exp (-((i-t)^2))) M]
  have h (i : ℕ) : Real.exp (-((i-t)^2)) ≤ lineCost * (f (i+1)-f i) := by
    unfold f
    rw [Nat.cast_add,Nat.cast_one,add_sub_right_comm]
    exact logistic_step _
  apply (sum_le_sum (s:=range M) fun i _ => h i).trans
  rw [←mul_sum,sum_range_sub f]
  have hx : 0 ≤ f 0 := by unfold f logistic; positivity
  have hy : f M ≤ 1 := (div_le_one (by positivity : 0 < 1+Real.exp ((M:ℝ)-t))).mpr
    (le_add_of_nonneg_left zero_le_one)
  exact mul_le_of_le_one_right lineCost_pos.le (by linarith only [hx,hy])

def side (N : ℕ) (u : ℝ) := ⌊Real.sqrt (width N u) / 2⌋₊ + 1

theorem side_pos (N : ℕ) (u : ℝ) : 0 < side N u := Nat.succ_pos _

theorem side_sq (hn : 0 < N) (u : ℝ) : width N u ≤ 4*(side N u:ℝ)^2 := by
  have hh : Real.sqrt (width N u)/2 ≤ (side N u:ℝ) := by
    rw [side,Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  have hs := pow_le_pow_left₀ (by positivity) hh 2
  rw [div_pow,Real.sq_sqrt (width_pos hn u).le] at hs
  linarith only [hs]

theorem grid_bound (hn : 0 < N) (i : Fin (side N u)) :
    (i.val:ℝ)^2 ≤ width N u / 4 := by
  have h : (i.val:ℝ) ≤ Real.sqrt (width N u)/2 :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)).trans (Nat.floor_le (by positivity))
  have hh := pow_le_pow_left₀ (by positivity) h 2
  rw [div_pow,Real.sq_sqrt (width_pos hn u).le] at hh
  norm_num at hh
  exact hh

end Squeezing.GraphEnergy.Volume
