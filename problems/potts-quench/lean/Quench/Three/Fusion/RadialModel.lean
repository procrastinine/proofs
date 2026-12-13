module

public import Quench.Three.Fusion.Laurent

/-!
# Analytic models for the two auxiliary eigenvalues

The powers of the radial variable in two physical rows cancel the
same powers in the scalar denominator. Both rational models are
regular at the added point.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Contour Inversion Complex

namespace Level

variable {n : ℕ} (L : Level n) (β : Bulk ell) {t s : ℂ}

def zModel (x : ℂ) :=
  L.polynomial 3 x * L.polynomial 4 x / (x^2 + 1 + x)^(2*n) - 1

def wModel (x : ℂ) :=
  parityFactor n * (L.polynomial (1/2) x * L.polynomial (7/2) x / (x^2 + 1)^(2*n))

theorem zModel_analytic : AnalyticAt ℂ L.zModel 0 := by
  have hd : Differentiable ℂ (fun x : ℂ => (x^2 + 1 + x)^(2*n)) := by fun_prop
  exact ((((L.polynomial_diff 3).analyticAt _).mul
    ((L.polynomial_diff 4).analyticAt _)).div (hd.analyticAt _) (by norm_num)).sub analyticAt_const

theorem wModel_analytic : AnalyticAt ℂ L.wModel 0 := by
  have hd : Differentiable ℂ (fun x : ℂ => (x^2 + 1)^(2*n)) := by fun_prop
  exact analyticAt_const.mul ((((L.polynomial_diff (1/2)).analyticAt _).mul
    ((L.polynomial_diff (7/2)).analyticAt _)).div (hd.analyticAt _) (by norm_num))

theorem radial_pair (a b x t : ℂ) :
    L.polynomial a (radial t) * L.polynomial b (radial t) /
      (radial t * x)^(2*n) = L.V (t+a) * L.V (t+b) / x^(2*n) := by
  rw [L.polynomial_at,L.polynomial_at,mul_mul_mul_comm,← pow_add,← two_mul,mul_pow,
    mul_div_mul_left _ _ (pow_ne_zero _ (radial_ne _))]

theorem zModel_at (h : t.im ≠ 0) : L.zModel (radial t) = L.z t := by
  rw [zModel,← normW_radial]
  rw [show radial t * normW t + radial t = radial t * (normW t + 1) by ring,
    L.radial_pair,← L.z_pair h,add_sub_cancel_left]

theorem wModel_at (t : ℂ) : L.wModel (radial t) = L.w t := by
  rw [wModel,← normW_radial,L.radial_pair,L.w_pair]

end Level

end Quench.Potts.Three.Spectral
end
