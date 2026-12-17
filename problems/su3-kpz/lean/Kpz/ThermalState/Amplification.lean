import Kpz.ThermalState.Layers

/-!
# A boundary correction as an imaginary-time evolution

The off-diagonal corner of the direct sum of two Hamiltonians evolves
by the first Hamiltonian on the left and by the second on the right.
This gives the same factorial locality estimates for the operator that
restores a bond as for the evolution of a spin.
-/

noncomputable section
open Matrix MeasureTheory Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Interval
namespace Kpz.ThermalState
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace Amplification

/-- Embedding into one of two orthogonal summands. -/
def put (b : Bool) : Matrix (ι × Bool) ι ℂ :=
  Matrix.of fun p i => if p.2 = b then (1 : Matrix ι ι ℂ) p.1 i else 0

/-- The upper right block. -/
def corner (A : Matrix ι ι ℂ) := put false * A * (put true)ᴴ

/-- Direct sum as a star algebra homomorphism. -/
def direct : (Bool → Matrix ι ι ℂ) →⋆ₐ[ℂ] Matrix (ι × Bool) (ι × Bool) ℂ :=
  { AlgHom.ofLinearMap
      (show (Bool → Matrix ι ι ℂ) →ₗ[ℂ] Matrix (ι × Bool) (ι × Bool) ℂ from
        { toFun := Matrix.blockDiagonal
          map_add' := Matrix.blockDiagonal_add
          map_smul' := Matrix.blockDiagonal_smul })
      Matrix.blockDiagonal_one Matrix.blockDiagonal_mul with
    map_star' := fun v => (Matrix.blockDiagonal_conjTranspose v).symm }

variable (A B : Matrix ι ι ℂ) (v : Bool → Matrix ι ι ℂ)

theorem direct_norm {m : ℝ} (hm : 0 ≤ m) (hv : ∀ b, ‖v b‖ ≤ m) : ‖direct v‖ ≤ m :=
  (NonUnitalStarAlgHom.norm_apply_le direct v).trans ((pi_norm_le_iff_of_nonneg hm).mpr hv)

theorem put_isometry (b : Bool) : (put (ι := ι) b)ᴴ * put b = 1 := by
  ext i j
  simp [put, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, eq_comm]

theorem put_norm [Nonempty ι] (b : Bool) : ‖put (ι := ι) b‖ = 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (put (ι := ι) b)
  rw [put_isometry, norm_one] at h
  nlinarith [norm_nonneg (put (ι := ι) b)]

theorem direct_put (b : Bool) : direct v * put b = put b * v b := by
  change blockDiagonal v * put b = _
  ext ⟨i,c⟩ j
  by_cases hc : c = b
  · subst c
    simp [put, Matrix.mul_apply, Fintype.sum_prod_type, blockDiagonal_apply, Matrix.one_apply]
  · simp [put, Matrix.mul_apply, Fintype.sum_prod_type, blockDiagonal_apply, Matrix.one_apply, hc]

theorem put_direct (b : Bool) : (put b)ᴴ * direct v = v b * (put b)ᴴ := by
  have h := congrArg Matrix.conjTranspose (direct_put (star v) b)
  rw [map_star, star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
    conjTranspose_mul, Pi.star_apply, star_eq_conjTranspose, conjTranspose_conjTranspose] at h
  exact h

theorem direct_corner : direct v * corner A = corner (v false * A) := by
  rw [corner, corner, ← Matrix.mul_assoc, ← Matrix.mul_assoc, direct_put]
  simp only [Matrix.mul_assoc]

theorem corner_direct : corner A * direct v = corner (A * v true) := by
  rw [corner, corner, Matrix.mul_assoc, put_direct]
  simp only [Matrix.mul_assoc]

theorem corner_sub : corner A - corner B = corner (A-B) := by
  rw [corner, corner, corner, Matrix.mul_sub, Matrix.sub_mul]

theorem corner_norm [Nonempty ι] : ‖corner A‖ = ‖A‖ := by
  apply le_antisymm
  · have h := (Matrix.l2_opNorm_mul (put false * A) (put true)ᴴ).trans
      (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    rw [Matrix.l2_opNorm_conjTranspose, put_norm, put_norm, one_mul, mul_one] at h
    exact h
  · have h := (Matrix.l2_opNorm_mul ((put false)ᴴ * corner A) (put true)).trans
      (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))
    rw [Matrix.l2_opNorm_conjTranspose, put_norm, put_norm, one_mul, mul_one] at h
    have he : (put false)ᴴ * corner A * put true = A := by
      rw [corner, ← Matrix.mul_assoc, ← Matrix.mul_assoc, put_isometry, Matrix.one_mul,
        Matrix.mul_assoc, put_isometry, Matrix.mul_one]
    rw [he] at h
    exact h

theorem weight_direct (t : ℝ) : weight (direct v) t = direct (fun b => weight (v b) t) := by
  have he (b : Bool) : NormedSpace.exp (t • (-v)) b = NormedSpace.exp (t • (-v b)) := by
    simpa only [Pi.evalRingHom_apply, Pi.smul_apply, Pi.neg_apply] using
      NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) (Pi.evalRingHom _ b) (continuous_apply b)
        (t • (-v)) ((NormedSpace.expSeries_radius_eq_top ℂ (Bool → Matrix ι ι ℂ)).symm ▸ edist_lt_top _ _)
  change NormedSpace.exp (t • (-blockDiagonal v)) = blockDiagonal (fun b => weight (v b) t)
  rw [← blockDiagonal_neg, ← blockDiagonal_smul, Matrix.exp_blockDiagonal]
  exact congrArg blockDiagonal (funext he)

theorem imaginary_corner (t : ℝ) :
    imaginary (direct v) t (corner A) = corner (weight (v false) (-t) * A * weight (v true) t) := by
  rw [imaginary, weight_direct, weight_direct, direct_corner, corner_direct]

end Amplification
end Kpz.ThermalState
