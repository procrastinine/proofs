module

public import Mbl.Heisenberg.Thermal.Hilbert
public import Mbl.Heisenberg.Model

/-!
# Thermal correlation of a finite spin system

For a self-adjoint Hamiltonian G and real inverse temperature β the state
is exactly the trace against exp(−βG), divided by the partition function.
No spectral decomposition or assumption about a limiting measure is used.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Thermal

open Mbl.Memory Mbl.Limits Matrix NormedSpace
open scoped Matrix.Norms.L2Operator InnerProductSpace

variable {K : Type*} [Fintype K] [DecidableEq K] {G X : Matrix K K ℂ}

/-- Gibbs expectation. -/
def gibbs (G : Matrix K K ℂ) (β : ℝ) (A : Matrix K K ℂ) : ℂ :=
  trace (exp ((-β) • G) * A) / trace (exp ((-β) • G))

def centered (G : Matrix K K ℂ) (β : ℝ) (X : Matrix K K ℂ) :=
  X - (gibbs G β X).re • (1 : Matrix K K ℂ)

/-- Real connected autocorrelation of a self-adjoint observable. -/
def correlation (G : Matrix K K ℂ) (β : ℝ) (X : Matrix K K ℂ) (t : ℝ) : ℝ :=
  let Y := centered G β X
  (gibbs G β (Y * orbit G Y t)).re

/-- Half of the exponent in the density matrix. -/
def weight (G : Matrix K K ℂ) (β : ℝ) : Matrix K K ℂ :=
  exp ((-β/2) • G)

theorem weight_commute (G : Matrix K K ℂ) (β : ℝ) :
    Commute G (weight G β) :=
  ((Commute.refl G).smul_right (-β/2)).exp_right

theorem weight_selfAdjoint (hG : IsSelfAdjoint G) (β : ℝ) :
    IsSelfAdjoint (weight G β) := by
  apply IsSelfAdjoint.exp
  rw [isSelfAdjoint_iff, star_smul, star_trivial, hG.star_eq]

theorem weight_sq (G : Matrix K K ℂ) (β : ℝ) :
    weight G β * weight G β = exp ((-β) • G) := by
  let : NormedAlgebra ℚ (Matrix K K ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  rw [weight, ← NormedSpace.exp_add_of_commute (Commute.refl _), ← add_smul, add_halves]

theorem partition (hG : IsSelfAdjoint G) (β : ℝ) :
    trace (exp ((-β) • G)) = ((‖pack (weight G β)‖ ^ 2 : ℝ) : ℂ) := by
  have h := pack_inner (weight G β) (weight G β)
  rw [(weight_selfAdjoint hG β).star_eq, weight_sq, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow] at h
  exact h.symm

/-- The vector representing a matrix observable in the Gibbs state. -/
def vector (G : Matrix K K ℂ) (β : ℝ) (A : Matrix K K ℂ) : HS K :=
  (↑(‖pack (weight G β)‖⁻¹) : ℂ) • pack (A * weight G β)

theorem vector_inner (hG : IsSelfAdjoint G) (β : ℝ) (A B : Matrix K K ℂ) :
    ⟪vector G β A,vector G β B⟫_ℂ = gibbs G β (star A * B) := by
  rw [vector, vector, inner_smul_left, inner_smul_right, Complex.conj_ofReal, pack_inner,
    star_mul, (weight_selfAdjoint hG β).star_eq, ← Matrix.mul_assoc, trace_mul_cycle,
    ← Matrix.mul_assoc, weight_sq, Matrix.mul_assoc, gibbs, partition hG,
    Complex.ofReal_inv]
  rw [Complex.ofReal_pow, div_eq_mul_inv, ← inv_pow]
  ring

theorem vector_evolution (hG : IsSelfAdjoint G) (β : ℝ) (A : Matrix K K ℂ) (t : ℝ) :
    (dynamics hG).U t (vector G β A) = vector G β (orbit G A t) := by
  change evolution hG t _ = _
  rw [vector, map_smul, evolution_pack, orbit_mul hG,
    orbit_eq_of_commute hG (weight_commute _ _), vector]

theorem vector_derivative (hG : IsSelfAdjoint G) (β : ℝ) (A : Matrix K K ℂ) :
    HasDerivAt (fun t => (dynamics hG).U t (vector G β A))
      (vector G β (Complex.I • (G * A - A * G))) 0 := by
  have he : Complex.I • (G * (A * weight G β) - A * weight G β * G) =
      (Complex.I • (G * A - A * G)) * weight G β := by
    rw [smul_mul_assoc, sub_mul, mul_assoc, mul_assoc A, (weight_commute G β).eq,
      ← mul_assoc A, mul_assoc G]
  have hd := derivative hG (A * weight G β)
  rw [he] at hd
  simp only [vector, map_smul]
  exact hd.const_smul (↑(‖pack (weight G β)‖⁻¹) : ℂ)

theorem centered_selfAdjoint (G : Matrix K K ℂ) (β : ℝ) (hX : IsSelfAdjoint X) :
    IsSelfAdjoint (centered G β X) := by
  rw [isSelfAdjoint_iff, centered, star_sub, hX.star_eq, star_smul, star_trivial, star_one]

theorem correlation_eq (hG : IsSelfAdjoint G) (hX : IsSelfAdjoint X) (β : ℝ) :
    correlation G β X = (dynamics hG).autocorrelation (vector G β (centered G β X)) := by
  funext t
  rw [Dynamics.autocorrelation, vector_evolution, vector_inner hG,
    (centered_selfAdjoint G β hX).star_eq]
  rfl

theorem continuous_correlation (hG : IsSelfAdjoint G) (hX : IsSelfAdjoint X) (β : ℝ) :
    Continuous (correlation G β X) := by
  rw [correlation_eq hG hX]
  exact Dynamics.continuous_autocorrelation _ _

theorem vector_norm_le [Nonempty K] (G : Matrix K K ℂ) (β : ℝ) (A : Matrix K K ℂ) :
    ‖vector G β A‖ ≤ ‖A‖ := by
  let : NormedAlgebra ℚ (Matrix K K ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  have h : 0 < ‖pack (weight G β)‖ := norm_pos_iff.mpr
    (pack.map_ne_zero_iff.mpr (NormedSpace.isUnit_exp _).ne_zero)
  rw [vector,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h),inv_mul_le_iff₀ h,mul_comm]
  exact pack_mul_le A (weight G β)

variable [Nonempty K]

theorem gibbs_norm_le (hG : IsSelfAdjoint G) (β : ℝ) (A : Matrix K K ℂ) :
    ‖gibbs G β A‖ ≤ ‖A‖ := by
  have h := vector_inner hG β 1 A
  rw [star_one, one_mul] at h
  rw [← h]
  exact (norm_inner_le_norm _ _).trans ((mul_le_mul (vector_norm_le _ _ _) (vector_norm_le _ _ _)
    (norm_nonneg _) (norm_nonneg _)).trans_eq (by rw [norm_one,one_mul]))

theorem centered_norm_le (hG : IsSelfAdjoint G) (β : ℝ) (hX : ‖X‖ ≤ 1) :
    ‖centered G β X‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_one, mul_one, Real.norm_eq_abs]
  linarith [(Complex.abs_re_le_norm _).trans (gibbs_norm_le hG β X)]

theorem correlation_bound (hG : IsSelfAdjoint G) (hX : IsSelfAdjoint X)
    (β : ℝ) (h : ‖X‖ ≤ 1) (t : ℝ) : |correlation G β X t| ≤ 4 := by
  rw [correlation_eq hG hX]
  refine (Dynamics.autocorrelation_bound _ _ _).trans ?_
  exact (pow_le_pow_left₀ (norm_nonneg _)
    ((vector_norm_le G β _).trans (centered_norm_le hG β h)) 2).trans_eq (by norm_num)

end Mbl.Heisenberg.Thermal
