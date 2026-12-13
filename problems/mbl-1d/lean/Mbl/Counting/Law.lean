module

public import Mbl.Transport.Tilt
public import Mbl.TraceBasis.Measurement
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Two measurements of a charge

For an arbitrary mixed state σ, measure the projections P, evolve by U
and measure P again. We keep the degeneracies of the measured values.
The total mass after replacing U by any matrix V is bounded by the
operator norm of V squared, independently of dimension.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting

open Finset Matrix NormedSpace Mbl.TraceBasis Mbl.Memory
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder

variable {K I : Type*} [Fintype K] [DecidableEq K] [Fintype I]
    {P : I → Matrix K K ℂ} {σ U M : Matrix K K ℂ} {m : I → ℝ}

/-- The operation B on a density matrix has this unnormalized weight. -/
def mass (σ B : Matrix K K ℂ) : ℝ := (trace (B * σ * star B)).re

/-- Joint probability of the first and second outcomes. -/
def joint (P : I → Matrix K K ℂ) (σ U : Matrix K K ℂ) (i j : I) : ℝ :=
  mass σ (P j * U * P i)

omit [DecidableEq K] in
lemma mass_nonneg (hσ : σ.PosSemidef) (B : Matrix K K ℂ) : 0 ≤ mass σ B :=
  (Complex.nonneg_iff.mp (hσ.mul_mul_conjTranspose_same B).trace_nonneg).1

omit [DecidableEq K] [Fintype I] in
lemma joint_nonneg (hσ : σ.PosSemidef) (U : Matrix K K ℂ) (i j : I) :
    0 ≤ joint P σ U i j := mass_nonneg hσ _

omit [DecidableEq K] in
lemma mass_trace (σ B : Matrix K K ℂ) :
    mass σ B = (trace (star B * B * σ)).re := by
  rw [mass, trace_mul_cycle]

omit [DecidableEq K] in
lemma mass_smul (σ B : Matrix K K ℂ) (r : ℝ) :
    mass σ (r • B) = r ^ 2 * mass σ B := by
  rw [mass, star_smul, star_trivial, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
    trace_smul, trace_smul, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul,
    mass, sq, mul_assoc r r]

lemma sum_projections (hp : Projective P) : ∑ i, P i = 1 :=
  (hasSum_fintype P).unique hp.total

omit [Fintype I] in
lemma self_projection (hp : Projective P) (i : I) : star (P i) * P i = P i := by
  rw [(hp.positive i).isHermitian.isSelfAdjoint.star_eq, hp.idempotent]

lemma sum_mass (hp : Projective P) (σ B : Matrix K K ℂ) :
    ∑ j, mass σ (P j * B) = mass σ B := by
  have h (j : I) : star (P j * B) * (P j * B) = star B * P j * B := by
    rw [star_mul, ← mul_assoc, mul_assoc (star B), self_projection hp]
  simp_rw [mass_trace, h]
  rw [← Complex.re_sum, ← trace_sum, ← Matrix.sum_mul, ← Matrix.sum_mul, ← Matrix.mul_sum,
    sum_projections hp, mul_one]

lemma sum_mass_initial (hp : Projective P) (σ : Matrix K K ℂ) :
    ∑ i, mass σ (P i) = (trace σ).re := by
  simpa only [mul_one, mass, star_one, one_mul] using sum_mass hp σ 1

lemma sum_joint (hp : Projective P) (σ U : Matrix K K ℂ) :
    ∑ i, ∑ j, joint P σ U i j = ∑ i, mass σ (U * P i) := by
  simp_rw [joint, mul_assoc, sum_mass hp]

lemma joint_normalized (hp : Projective P) (ht : trace σ = 1)
    (hu : U ∈ unitary (Matrix K K ℂ)) :
    ∑ i, ∑ j, joint P σ U i j = 1 := by
  have h (i : I) : mass σ (U * P i) = mass σ (P i) := by
    rw [mass_trace, star_mul, ← mul_assoc, mul_assoc (star (P i)),
      (Unitary.mem_iff.mp hu).1, mul_one, ← mass_trace]
  rw [sum_joint hp]
  simp_rw [h]
  rw [sum_mass_initial hp, ht, Complex.one_re]

private lemma trace_mono_right (hσ : σ.PosSemidef) {A B : Matrix K K ℂ} (h : A ≤ B) :
    (trace (A * σ)).re ≤ (trace (B * σ)).re := by
  obtain ⟨V, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hσ.nonneg
  have he := (Complex.nonneg_iff.mp
      ((Matrix.le_iff.mp h).mul_mul_conjTranspose_same V).trace_nonneg).1
  rw [mul_sub, sub_mul, trace_sub, Complex.sub_re] at he
  rw [← mul_assoc, ← mul_assoc, trace_mul_cycle, trace_mul_cycle B]
  exact sub_nonneg.mp he

lemma mass_mul_le (hσ : σ.PosSemidef) (V B : Matrix K K ℂ) :
    mass σ (V * B) ≤ ‖V‖ ^ 2 * mass σ B := by
  have h := star_left_conjugate_le_conjugate
    (CStarAlgebra.star_mul_le_algebraMap_norm_sq V) B
  rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc] at h
  rw [mass_trace, star_mul, ← mul_assoc, mul_assoc (star B) (star V), mass_trace]
  have h' := trace_mono_right hσ h
  rw [smul_mul_assoc, trace_smul, Complex.smul_re, smul_eq_mul] at h'
  exact h'

lemma joint_norm_bound (hp : Projective P) (hσ : σ.PosSemidef) (ht : trace σ = 1)
    (V : Matrix K K ℂ) :
    ∑ i, ∑ j, joint P σ V i j ≤ ‖V‖ ^ 2 := by
  rw [sum_joint hp]
  refine (sum_le_sum (fun i _ => mass_mul_le hσ V (P i))).trans_eq ?_
  rw [← Finset.mul_sum, sum_mass_initial hp, ht, Complex.one_re, mul_one]

end Mbl.Counting

