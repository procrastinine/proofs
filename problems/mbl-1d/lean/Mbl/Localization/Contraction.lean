module

public import Mbl.Localization.Fock
public import Mbl.Probability.Pencil

/-!
# One-particle correlations in a filled state

In a joint eigenstate of all occupations, projecting an annihilation
operator onto the occupied modes leaves its action on the state unchanged.
The corresponding creation operator kills the state. These two identities
compute the correlation kernel by a single anticommutation.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Finset Matrix Mbl.Memory.Ising Mbl.Probability

namespace CAR

variable {I B : Type*} [Fintype I] [DecidableEq I] [CStarAlgebra B]

/-- Project a wave function onto the occupied modes of x. -/
def occupied (x : Bits I) (u : I → ℝ) (a : I) : ℝ := if x a then u a else 0

/-- Projection kernel evaluated between two wave functions. -/
def kernel (x : Bits I) (u v : I → ℝ) : ℝ := occupied x u ⬝ᵥ v

omit [DecidableEq I] in
lemma kernel_sum (x : Bits I) (u v : I → ℝ) :
    kernel x u v = ∑ i, if x i then u i * v i else 0 := by
  simp [kernel, occupied, dotProduct, ite_mul]

omit [DecidableEq I] in
lemma kernel_comm (x : Bits I) (u v : I → ℝ) : kernel x u v = kernel x v u := by
  simp only [kernel_sum, mul_comm]

lemma waves_anti (F : CAR I B) (u v : I → ℝ) :
    F.wave u * F.wave v + F.wave v * F.wave u = 0 := by
  have he : F.wave v = ∑ j, v j • F.c j := rfl
  rw [he]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    ← Finset.sum_add_distrib, ← smul_add, F.wave_anti, smul_zero, Finset.sum_const_zero]

lemma creators_anti (F : CAR I B) (u v : I → ℝ) :
    star (F.wave u) * star (F.wave v) = -(star (F.wave v) * star (F.wave u)) := by
  have h := congrArg star (F.waves_anti v u)
  rw [star_add, star_mul, star_mul, star_zero] at h
  exact eq_neg_of_add_eq_zero_left h

lemma waves_mixed (F : CAR I B) (u v : I → ℝ) :
    F.wave u * star (F.wave v) + star (F.wave v) * F.wave u =
      (v ⬝ᵥ u) • (1 : B) := by
  have he : star (F.wave v) = ∑ j, v j • star (F.c j) := by
    simp only [wave, star_sum, star_smul, star_trivial]
  rw [he]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    ← Finset.sum_add_distrib, ← smul_add, F.wave_mixed, smul_smul, Finset.sum_smul,
    dotProduct]

open scoped Matrix.Norms.L2Operator

variable {K : Type*} [Fintype K] [DecidableEq K]
    {F : CAR I (Matrix K K ℂ)} {x : Bits I} {w : K → ℂ}

omit [Fintype I] in
lemma Filled.empty (h : F.Filled x w) {i : I} (hi : x i = false) : F.c i *ᵥ w = 0 := by
  have he : F.c i * occupation (F.c i) = F.c i := by
    have hc := eq_sub_of_add_eq (F.mixed_self i)
    rw [occupation, ← Matrix.mul_assoc, hc, sub_mul, one_mul, occupation,
      Matrix.mul_assoc, F.square_zero, mul_zero, sub_zero]
  conv_lhs => lhs; rw [← he]
  rw [← mulVec_mulVec, h.action]
  simp [hi]

omit [Fintype I] in
lemma Filled.full (h : F.Filled x w) {i : I} (hi : x i = true) : star (F.c i) *ᵥ w = 0 := by
  have he : star (F.c i) * occupation (F.c i) = 0 := by
    rw [occupation, ← Matrix.mul_assoc, ← star_mul, F.square_zero, star_zero, zero_mul]
  have hv : occupation (F.c i) *ᵥ w = w := by simp [h.action, hi]
  conv_lhs => rhs; rw [← hv]
  rw [mulVec_mulVec, he, zero_mulVec]

lemma Filled.project (h : F.Filled x w) (u : I → ℝ) :
    F.wave (occupied x u) *ᵥ w = F.wave u *ᵥ w := by
  simp only [wave, Matrix.sum_mulVec, Matrix.smul_mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases hi : x i
  · simp [occupied, hi, h.empty hi]
  · simp [occupied, hi]

lemma Filled.project_star (h : F.Filled x w) (u : I → ℝ) :
    star (F.wave (occupied x u)) *ᵥ w = 0 := by
  simp only [wave, star_sum, star_smul, star_trivial, Matrix.sum_mulVec, Matrix.smul_mulVec]
  refine Finset.sum_eq_zero fun i _ => ?_
  cases hi : x i
  · simp [occupied, hi]
  · simp [h.full hi]

lemma Filled.contract (h : F.Filled x w) (u v : I → ℝ) :
    (star (F.wave (occupied x u)) * F.wave v) *ᵥ w = kernel x u v • w := by
  rw [eq_sub_of_add_eq' (F.waves_mixed v (occupied x u)), sub_mulVec,
    smul_mulVec, one_mulVec, ← mulVec_mulVec, h.project_star, mulVec_zero, sub_zero]
  rfl

lemma Filled.project_left (h : F.Filled x w) (u : I → ℝ) (X : Matrix K K ℂ) :
    elem w (star (F.wave u) * X) w = elem w (star (F.wave (occupied x u)) * X) w := by
  have he (A : Matrix K K ℂ) :
      elem w (star A * X) w = star (A *ᵥ w) ⬝ᵥ X *ᵥ w := by
    rw [elem, star_mulVec, ← star_eq_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec]
  rw [he, he, h.project]

/-- Two-point contraction for arbitrary real wave functions. -/
theorem Filled.two_point (h : F.Filled x w) (u v : I → ℝ) :
    elem w (star (F.wave u) * F.wave v) w = (kernel x u v : ℂ) := by
  rw [h.project_left, elem, h.contract, dotProduct_smul, h.unit, Complex.real_smul, mul_one]

end CAR

end Mbl.Localization
