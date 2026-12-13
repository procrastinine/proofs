module

public import Quench.Protocol.Normalized

/-!
# The cost of changing a Gibbs weight

Write `g` for the logarithm of the likelihood ratio between the
reference and prepared eigenvalues. Convexity and the tangent to
the exponential give a scalar bound. A weighted Cauchy inequality
then controls an arbitrary interference amplitude.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex

namespace Quench.Protocol

variable {e : ℝ}

theorem power_contrast (he : 0 ≤ e) (he' : e ≤ 1/2) (g : ℝ) :
    (Real.exp (e*g)-1)^2 ≤ 2*e*(Real.exp g - 1 - g) := by
  have h := convexOn_exp.2 (mem_univ g) (mem_univ (0:ℝ)) (show 0 ≤ 2*e by positivity)
    (show 0 ≤ 1-2*e by linarith) (by ring)
  simp only [smul_eq_mul,mul_zero,add_zero,Real.exp_zero,mul_one] at h
  rw [show 2*e*g=e*g+e*g by ring,Real.exp_add] at h
  nlinarith [Real.add_one_le_exp (e*g)]

variable {J : Type*} [Fintype J] {w g : J → ℝ} {u v : J → ℂ} {D : ℝ}

theorem weighted_contrast (hw : ∀ j, 0 ≤ w j)
    (hg : ∑ j, w j * Real.exp (g j) ≤ ∑ j, w j)
    (hd : ∑ j, w j * (-g j) ≤ D) (he : 0 ≤ e) (he' : e ≤ 1/2) :
    (∑ j, w j * (Real.exp (e*g j)-1)^2) ≤ 2*e*D := by
  calc
    _ ≤ ∑ j, w j * (2*e*(Real.exp (g j)-1-g j)) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (power_contrast he he' _) (hw j)
    _ = 2*e*((∑ j, w j * Real.exp (g j)) - (∑ j, w j) + ∑ j, w j * (-g j)) := by
      rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem weighted_cauchy (hw : ∀ j, 0 ≤ w j) (u v : J → ℂ) :
    ‖∑ j, (w j : ℂ) * u j * v j‖^2 ≤
      (∑ j, w j * ‖u j‖^2) * ∑ j, w j * ‖v j‖^2 := by
  let f := fun j => Real.sqrt (w j) * ‖u j‖
  let k := fun j => Real.sqrt (w j) * ‖v j‖
  have h1 (j : J) : ‖(w j : ℂ) * u j * v j‖ = f j * k j := by
    unfold f k
    rw [norm_mul,norm_mul,Complex.norm_of_nonneg (hw j),mul_mul_mul_comm,
      ← sq,Real.sq_sqrt (hw j),mul_assoc]
  have h2 (j : J) : f j ^ 2 = w j * ‖u j‖ ^ 2 := by
    unfold f
    rw [mul_pow,Real.sq_sqrt (hw j)]
  have h3 (j : J) : k j ^ 2 = w j * ‖v j‖ ^ 2 := by
    unfold k
    rw [mul_pow,Real.sq_sqrt (hw j)]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
  simp only [h1,← h2,← h3]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ f k

def thermalChange (w g : J → ℝ) (u v : J → ℂ) (e : ℝ) : ℂ :=
  ∑ j, (w j : ℂ) * (u j * ((Real.exp (e*g j)-1 : ℝ) : ℂ)) * v j

theorem thermalChange_sq (hw : ∀ j, 0 ≤ w j)
    (hg : ∑ j, w j * ‖u j‖^2 * Real.exp (g j) ≤ ∑ j, w j * ‖u j‖^2)
    (hd : ∑ j, w j * ‖u j‖^2 * (-g j) ≤ D) (hv : ∑ j, w j * ‖v j‖^2 ≤ 1)
    (he : 0 ≤ e) (he' : e ≤ 1/2) :
    ‖thermalChange w g u v e‖ ^ 2 ≤ 2*e*D := by
  refine (weighted_cauchy hw _ _).trans ((mul_le_of_le_one_right
    (Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (sq_nonneg _)) hv).trans ?_)
  simp only [norm_mul,mul_pow,norm_real,Real.norm_eq_abs,sq_abs,← mul_assoc]
  exact weighted_contrast (w := fun j => w j * ‖u j‖^2)
    (fun j => mul_nonneg (hw j) (sq_nonneg _)) hg hd he he'

end Quench.Protocol
end
