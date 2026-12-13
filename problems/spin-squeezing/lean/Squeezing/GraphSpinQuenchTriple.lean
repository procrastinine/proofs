module

public import Squeezing.GraphSpinQuenchMultiplicity

@[expose] public section

/-!
# The exact three-flip norm and its bound by squared row energies
-/

noncomputable section
namespace Squeezing.GraphSpin.Quench
open ChainOperators GuardHilbert GraphEnergy HybridCasimir SpinTraces OAT
  GraphDynamics Conjecture GibbsSymmetry
open scoped InnerProductSpace
open Finset
open Complex (I)
open Sharp (bilinear)
open WeightedTorque (spin_total)

variable {N : ℕ} {T U D : Mat N} {A B : Single} {i j k : Fin N}

open Radius (ket_up)
open Exchange HybridProduct

def weight (D : Mat N) (b : Config N) : ℝ :=
  ∑ i, ∑ j, ∑ k, hit b i j k * (D i j*D j k)

theorem triple_read (D : Mat N) (b : Config N) :
    ⟪ket b,triple D⟫_ℂ = I/8*(weight D b:ℂ) := by
  simp only [triple,inner_sum,inner_smul_right,weight,Complex.ofReal_sum,mul_sum,
    Complex.ofReal_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  by_cases hij : i=j
  · simp [face,hit,hij]
  by_cases hjk : j=k
  · simp [face,hit,hjk]
  by_cases hik : i=k
  · simp [face,hit,hik]
  simp only [face,ne_eq,hij,hjk,hik,not_false_eq_true,and_self,ite_true,
    three_y hij hjk hik,inner_smul_right,ket_inner,hit,true_and]
  split_ifs <;> push_cast <;> ring

theorem weight_sq (D : Mat N) (b : Config N) :
    (weight D b)^2 ≤ 6 * (∑ i, ∑ j, ∑ k, hit b i j k*((D i j*D j k)^2)) := by
  let P := Fin N × Fin N × Fin N
  have h := sum_mul_sq_le_sq_mul_sq univ (fun a : P => hit b a.1 a.2.1 a.2.2)
    (fun a : P => hit b a.1 a.2.1 a.2.2 * (D a.1 a.2.1*D a.2.1 a.2.2))
  have hh (i j k : Fin N) (x : ℝ) : hit b i j k * (hit b i j k*x) = hit b i j k*x := by
    rw [←mul_assoc,←sq,hit_sq]
  have he (i j k : Fin N) (x : ℝ) : (hit b i j k*x)^2 = hit b i j k*x^2 := by
    rw [mul_pow,hit_sq]
  simp only [P,Fintype.sum_prod_type,hit_sq,he,hh] at h
  exact h.trans (mul_le_mul_of_nonneg_right (hit_count b)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (hit_nonneg _ _ _ _) (sq_nonneg _)))

theorem weight_sum (D : Mat N) :
    (∑ b, (weight D b)^2) ≤ 6*(∑ i, ∑ j, ∑ k, (D i j*D j k)^2) := by
  apply (sum_le_sum (s:=univ) fun b _ => weight_sq D b).trans
  rw [←mul_sum,sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun k _ => ?_
  rw [←sum_mul]
  exact mul_le_of_le_one_left (sq_nonneg _) (hit_sum _ _ _)

theorem triple_norm (D : Mat N) :
    ‖triple D‖^2 = (∑ b, (weight D b)^2)/64 := by
  rw [←DiffuseSpin.ket_parseval,sum_div]
  refine sum_congr rfl fun b _ => ?_
  rw [triple_read,norm_mul,norm_div,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
    mul_pow,sq_abs]
  norm_num
  ring

theorem path_energy (hs : D.IsSymm) :
    (∑ i, ∑ j, ∑ k, (D i j*D j k)^2) = ∑ j, rowSq D j ^ 2 := by
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [mul_pow,←mul_sum,←sum_mul]
  rw [sq (rowSq D j),rowSq,show (∑ i, D i j ^ 2) = ∑ i, D j i ^ 2 from
    sum_congr rfl (fun i _ => by rw [hs.apply i j])]

theorem triple_bound (hs : D.IsSymm) :
    ‖triple D‖^2 ≤ 6*(∑ j, rowSq D j ^ 2)/64 := by
  rw [triple_norm,←path_energy hs]
  exact div_le_div_of_nonneg_right (weight_sum D) (by norm_num)

theorem orthogonal (D : Mat N) (u : Fin N → ℝ) :
    ⟪row Y u (plusX N),triple D⟫_ℂ = 0 := by
  simp only [row,sum_apply,smul_apply,single_y,sum_inner,inner_smul_left,triple_read,
    weight,not_single,zero_mul,sum_const_zero,Complex.ofReal_zero,mul_zero]

namespace Bonds
variable (h : Bonds T U)
include h

theorem acceleration_norm :
    ‖flow T U (flow T U (jy N)) (plusX N)‖^2 =
      ((∑ i, (curvature T (T-U) i)^2) + ∑ b, (weight (T-U) b)^2)/64 := by
  rw [h.acceleration,norm_add_sq (𝕜:=ℂ),inner_smul_left,orthogonal,mul_zero,
    norm_smul,mul_pow,row_norm_y,triple_norm]
  norm_num
  ring

theorem acceleration_bound :
    ‖flow T U (flow T U (jy N)) (plusX N)‖^2 ≤
      ((∑ i, (curvature T (T-U) i)^2) + 6*(∑ j, rowSq (T-U) j ^ 2))/64 := by
  rw [h.acceleration_norm,←path_energy h.symm]
  exact div_le_div_of_nonneg_right (add_le_add le_rfl (weight_sum _)) (by norm_num)

end Bonds

end Squeezing.GraphSpin.Quench
