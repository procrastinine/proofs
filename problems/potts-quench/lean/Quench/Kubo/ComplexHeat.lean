module

public import Quench.Kubo.Field
public import Quench.Kubo.TiltBound

/-!
# Complex matrices for the shifted Gibbs weight and real-time motion
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Kubo

open Matrix
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {n : ℕ} {p β t τ : ℝ} {f : C → ℝ}

local notation "X" => (Fin n → C)


open scoped Matrix.Norms.Operator

open NormedSpace

variable {A R : ℝ}

def embed (I : Type*) [Fintype I] [DecidableEq I] :
    Matrix I I ℝ →ₐ[ℝ] Matrix I I ℂ :=
  (Algebra.ofId ℝ ℂ).mapMatrix

theorem embed_apply {I : Type*} [Fintype I] [DecidableEq I] (D : Matrix I I ℝ) :
    embed I D = D.map Complex.ofReal := rfl

theorem embed_exp {I : Type*} [Fintype I] [DecidableEq I] (D : Matrix I I ℝ) :
    embed I (exp D) = exp (embed I D) := by
  let +nondep : NormedAlgebra ℚ (Matrix I I ℝ) := NormedAlgebra.restrictScalars ℚ ℝ _
  let +nondep : NormedAlgebra ℚ (Matrix I I ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
  exact NormedSpace.map_exp (embed I) (embed I).toLinearMap.continuous_of_finiteDimensional _

theorem embed_trace {I : Type*} [Fintype I] [DecidableEq I] (D : Matrix I I ℝ) :
    trace (embed I D) = ↑(trace D) := by simp [embed_apply,trace]

def exponent (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C] (n : ℕ) (β : ℝ) :=
  embed (Fin n → C) (β • ((n * bulkEnergy C) • (1 : Matrix (Fin n → C) (Fin n → C) ℝ) -
    H (finRotate n)))

theorem norm_partition (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C] (n : ℕ) (β : ℝ) :
    ‖trace (exp (exponent C n β))‖ = trace (heatMatrix C n β) := by
  rw [exponent,← embed_exp,embed_trace,Complex.norm_real]
  exact Real.norm_of_nonneg (partition_pos C n β).le

theorem exponent_hermitian (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C] (n : ℕ) (β : ℝ) :
    (exponent C n β).IsHermitian := by
  rw [exponent,map_smul,map_sub,map_smul,map_one]
  have hh : (embed (Fin n → C) (H (finRotate n))).IsHermitian := H_conjTranspose _ _
  exact (((isHermitian_one).smul (by rfl)).sub hh).smul (by rfl)

omit [Nonempty C] in
theorem motion_inverse (C : Type*) [Fintype C] [DecidableEq C] (n : ℕ) (t : ℝ) :
    unitary C n (-t) = (unitary C n t)⁻¹ := by
  rw [unitary,unitary,Complex.ofReal_neg,mul_neg,neg_smul,Matrix.exp_neg]

omit [Nonempty C] in
theorem motion_adjoint (C : Type*) [Fintype C] [DecidableEq C] (n : ℕ) (t : ℝ) :
    (unitary C n t)ᴴ = unitary C n (-t) := by
  rw [unitary,unitary,← Matrix.exp_conjTranspose,Matrix.conjTranspose_smul,H_conjTranspose]
  simp

omit [Nonempty C] in
theorem motion_unit (C : Type*) [Fintype C] [DecidableEq C] (n : ℕ) (t : ℝ) :
    unitary C n (-t) * unitary C n t = 1 := by
  have he (B : Matrix (Fin n → C) (Fin n → C) ℂ) : exp (-B) * exp B = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl B).neg_left,neg_add_cancel,exp_zero]
  rw [unitary,unitary,Complex.ofReal_neg,mul_neg,neg_smul,he]

theorem motion_commute (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C] (n : ℕ) (t β : ℝ) :
    Commute (unitary C n t) (exponent C n β) := by
  rw [unitary,exponent,map_smul,map_sub,map_smul,map_one,embed_apply]
  exact (((((Commute.one_right _).smul_right _).sub_right (Commute.refl _)).smul_right
    _).smul_left _).exp_left

end Quench.Potts.Kubo
end
