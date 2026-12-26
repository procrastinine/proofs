import Kpz.ThermalTransport.Volume
import Kpz.ThermalState.DualLocality
import Kpz.ThermalState.GibbsNorm

/-!
# Boundary operations in Gibbs norm

The tracial partial trace need not be orthogonal for the Gibbs inner
product. We control its norm by writing it as a finite sum of left and
right multiplications. Only the right multiplications need imaginary
time evolution.
-/

noncomputable section
open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian Kpz.ThermalState
open scoped Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport.Weighted

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Hilbert–Schmidt representative before dividing by the partition
function. -/
def rep (H : Matrix ι ι ℂ) (β : ℝ) : Matrix ι ι ℂ →ₗ[ℂ] EuclideanSpace ℂ (ι × ι) where
  toFun A := hsEquiv (A * weight H (β/2))
  map_add' _ _ := by rw [add_mul,map_add]
  map_smul' _ _ := by rw [Matrix.smul_mul,map_smul]; rfl

variable (H : Matrix ι ι ℂ) (β : ℝ) (A B : Matrix ι ι ℂ)

private theorem hr_left : hr (A * B) ≤ ‖A‖ * hr B :=
  hr_mul_le (D := A) (norm_nonneg _) (fun v =>
    Matrix.l2_opNorm_mulVec A ((EuclideanSpace.equiv ι ℂ).symm v)) B

theorem left : ‖rep H β (A * B)‖ ≤ ‖A‖ * ‖rep H β B‖ := by
  change hr (A * B * weight H (β/2)) ≤ ‖A‖ * hr _
  rw [Matrix.mul_assoc]
  exact hr_left _ _

theorem right : ‖rep H β (A * B)‖ ≤ ‖imaginary H (β/2) B‖ * ‖rep H β A‖ := by
  have e : A * B * weight H (β/2) = A * weight H (β/2) * imaginary H (β/2) B := by
    rw [imaginary,Matrix.mul_assoc A (weight _ _),← Matrix.mul_assoc (weight _ _),
      ← Matrix.mul_assoc (weight _ _),weight_mul_neg,Matrix.one_mul,Matrix.mul_assoc]
  change hr (A * B * weight H (β/2)) ≤ _ * hr _
  rw [e,← hr_conjTranspose,Matrix.conjTranspose_mul]
  exact (hr_left _ _).trans_eq (by rw [hr_conjTranspose,Matrix.l2_opNorm_conjTranspose])

variable [Nonempty ι]

theorem covariance_le (hH : Hᴴ = H) :
    (covariance H A A β).re ≤ ‖rep H β A‖^2 / (partition H β).re := by
  change _ ≤ ‖hsEquiv (A * weight H (β/2))‖^2 / (partition H β).re
  rw [← gibbs_norm_sq H A β hH,covariance,connected,Complex.sub_re,← gibbs_star H _ _ hH]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  nlinarith [sq_nonneg (gibbs H β A).re,sq_nonneg (gibbs H β A).im]

theorem covariance_center (hH : Hᴴ = H) (z : ℂ) :
    covariance H (A - z • 1) (A - z • 1) β = covariance H A A β := by
  have h : centered H β (A - z • 1) = centered H β A := by
    rw [ThermalState.centered,ThermalState.centered,gibbs_sub,gibbs_smul,gibbs_one H β hH,mul_one,sub_smul]
    abel
  rw [centered_pair _ _ _ _ hH,h,← centered_pair _ _ _ _ hH]

theorem covariance_bound (hH : Hᴴ = H) {L : ℝ} {z : ℂ}
    (h : ‖rep H β (B - z • 1)‖ ≤ L * ‖rep H β (centered H β A)‖) :
    (covariance H B B β).re ≤ L^2 * (covariance H A A β).re := by
  rw [← covariance_center H β B hH z]
  refine (covariance_le H β _ hH).trans ?_
  rw [centered_pair H A A β hH,gibbs_norm_sq H _ β hH,← mul_div_assoc,← mul_pow]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h 2) (partition_pos H β hH).le

end Kpz.ThermalTransport.Weighted
