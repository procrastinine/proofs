module

public import Squeezing.SharpPressureComponent

@[expose] public section

/-!
# A cut between sites measured on different axes

Subtracting a sign conjugate leaves twice the original coupling
across the cut and zero within either side. This doubles the operator
norm bound. On averaging, the sum of squared entries grows by at most
a factor of two.
-/

noncomputable section
namespace Squeezing.SharpPressure

open GraphEnergy Exchange ThermalQuench
open ProductEnergy.TwoPoint (cut cut_entry fair fair_total fair_nonneg)
open Finset hiding diag

variable {N : ℕ} {T : Mat N} {r : ℝ}

def signs (b : Config N) : Mat N := Matrix.diagonal (fun i => sgn (b i))
def split (T : Mat N) (b : Config N) := T - signs b * T * signs b

theorem signs_star (b : Config N) : Matrix.conjTranspose (signs b) = signs b :=
  (Matrix.isHermitian_diagonal _).eq

theorem signs_square (b : Config N) : signs b * signs b = 1 := by
  rw [signs,Matrix.diagonal_mul_diagonal,←Matrix.diagonal_one]
  congr 1
  funext i
  cases b i <;> simp [sgn]

theorem split_apply (T : Mat N) (b : Config N) (i j : Fin N) :
    split T b i j = if b i = b j then 0 else 2*T i j := by
  rw [split,Matrix.sub_apply,signs,Matrix.mul_diagonal,Matrix.diagonal_mul]
  cases b i <;> cases b j <;> norm_num [sgn] <;> ring

theorem split_symm (hs : T.IsSymm) (b : Config N) : (split T b).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply,split_apply,split_apply,hs.apply i j]
  cases b i <;> cases b j <;> rfl

theorem split_bound (b : Config N)
    (hl : (r • (1:Mat N) + T).PosSemidef)
    (hu : (r • (1:Mat N) - T).PosSemidef) :
    ((r+r) • (1:Mat N) + split T b).PosSemidef ∧
    ((r+r) • (1:Mat N) - split T b).PosSemidef := by
  have h₁ := hl.mul_mul_conjTranspose_same (signs b)
  have h₂ := hu.mul_mul_conjTranspose_same (signs b)
  rw [signs_star,mul_add,Matrix.mul_smul,mul_one,add_mul,Matrix.smul_mul,signs_square] at h₁
  rw [signs_star,mul_sub,Matrix.mul_smul,mul_one,sub_mul,Matrix.smul_mul,signs_square] at h₂
  constructor
  · convert hl.add h₂ using 1
    rw [split,add_smul]
    abel
  convert hu.add h₁ using 1
  rw [split,add_smul]
  abel

theorem split_diag (T : Mat N) (b : Config N) : diag (split T b) = 0 := by
  simp [diag,split_apply]

theorem split_cost (T : Mat N) :
    ∑ b, fair b * frob (split T b) ≤ 2*frob T := by
  simp only [frob,Finset.mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  by_cases h : i = j
  · subst j
    simp [split_apply]
    positivity
  have he (b : Config N) : (split T b i j)^2 =
      (if b i = true ∧ b j = false then (1:ℝ) else 0)*(4*(T i j)^2) +
      (if b j = true ∧ b i = false then (1:ℝ) else 0)*(4*(T i j)^2) := by
    rw [split_apply]
    cases b i <;> cases b j <;> norm_num <;> ring
  simp only [he,mul_add,←mul_assoc,sum_add_distrib,←Finset.sum_mul,
    ProductEnergy.TwoPoint.cut_mass i j h,ProductEnergy.TwoPoint.cut_mass j i (Ne.symm h)]
  exact le_of_eq (by ring)

end Squeezing.SharpPressure
