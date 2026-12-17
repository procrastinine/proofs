import Kpz.ThermalState.Gibbs
import Kpz.Lax.Rect

/-!
# Cauchy–Schwarz in a finite Gibbs state

Right multiplication by the half weight embeds the space of observables
into Hilbert–Schmidt space. This gives the thermal Cauchy–Schwarz
inequality and the operator norm bound with no dimension factor.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator Interval
namespace Kpz.ThermalState
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open Kpz.Lax
open scoped InnerProductSpace

variable (H A B : Matrix ι ι ℂ) (β : ℝ) [Nonempty ι]

theorem gibbs_nonneg (hH : Hᴴ = H) : 0 ≤ (gibbs H β (Aᴴ * A)).re := by
  rw [gibbs_norm_sq H A β hH]
  exact div_nonneg (sq_nonneg _) (partition_pos H β hH).le

omit [Nonempty ι] in
theorem gibbs_inner (hH : Hᴴ = H) :
    gibbs H β (Aᴴ * B) = ⟪hsEquiv (A * weight H (β/2)), hsEquiv (B * weight H (β/2))⟫_ℂ /
      (partition H β).re := by
  have hZ : ((partition H β).re : ℂ) = partition H β := by
    apply Complex.ext <;> simp [partition_im H β hH]
  rw [hZ, gibbs, inner_hsEquiv, Matrix.conjTranspose_mul,
    ← Matrix.mul_assoc _ B (weight H (β/2)), Matrix.mul_assoc _ Aᴴ B,
    Matrix.trace_mul_cycle _ _ (weight H (β/2)), weight_conjTranspose H _ hH,
    ← weight_add, add_halves]

theorem gibbs_cauchy (hH : Hᴴ = H) :
    ‖gibbs H β (Aᴴ * B)‖^2 ≤ (gibbs H β (Aᴴ * A)).re * (gibbs H β (Bᴴ * B)).re := by
  rw [gibbs_inner H A B β hH, gibbs_norm_sq H A β hH, gibbs_norm_sq H B β hH,
    norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (partition_pos H β hH),
    div_pow, div_mul_div_comm, ← sq, ← mul_pow]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
    (norm_inner_le_norm _ _) _) (sq_nonneg _)

theorem gibbs_square_le (hH : Hᴴ = H) :
    (gibbs H β (Aᴴ * A)).re ≤ ‖A‖^2 := by
  have h := hr_mul_le (D := A) (norm_nonneg A)
    (fun v => Matrix.l2_opNorm_mulVec A ((EuclideanSpace.equiv ι ℂ).symm v))
    (weight H (β/2))
  have hZ : (partition H β).re = hr (weight H (β/2))^2 := by
    rw [hr_sq, weight_factor H β hH, partition]
  rw [gibbs_norm_sq H A β hH, div_le_iff₀ (partition_pos H β hH), hZ, ← mul_pow]
  exact pow_le_pow_left₀ (hr_nonneg _) h 2

theorem norm_gibbs_le (hH : Hᴴ = H) : ‖gibbs H β A‖ ≤ ‖A‖ := by
  have h := gibbs_cauchy H 1 A β hH
  rw [conjTranspose_one, Matrix.one_mul, Matrix.one_mul, gibbs_one H β hH, Complex.one_re,
    one_mul] at h
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h.trans (gibbs_square_le H A β hH))

end Kpz.ThermalState
