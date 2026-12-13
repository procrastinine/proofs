module

public import Quench.Potts.Twist.Row

/-!
# Translation and transpose of a twisted transfer

A physical forward shift acts on kets. Its transpose therefore reads
the shifted configuration at the row index. In the endpoint relation
this distinction determines exactly which shift accompanies the
complementary spectral parameter.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Twist

open Matrix

variable {J C : Type*} [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
  (D : Twist J C)

/-- The physical left shift, denoted S in the row formulas. -/
def physical : Matrix (J → C) (J → C) ℝ :=
  Matrix.of fun b a => if D.advance a = b then 1 else 0

omit [Fintype C] [DecidableEq J] in
theorem plain_physical_transpose (C : Type*) [DecidableEq C] (s : Equiv.Perm J) :
    (plain C s).physicalᵀ = shift s := rfl

omit [Fintype C] [DecidableEq J] in
theorem plain_physical (C : Type*) [DecidableEq C] (s : Equiv.Perm J) :
    (plain C s).physical = shift s.symm := by
  rw [← shift_transpose, ← plain_physical_transpose, Matrix.transpose_transpose]

theorem mul_shift (X : Matrix (J → C) (J → C) ℝ) (b a : J → C) :
    (X * D.physical) b a = X b (D.advance a) := by
  simp [Matrix.mul_apply, physical, mul_ite]

theorem shift_mul (X : Matrix (J → C) (J → C) ℝ) (b a : J → C) :
    (D.physical * X) b a = X (D.advance.symm b) a := by
  simp [Matrix.mul_apply, physical, ← Equiv.eq_symm_apply, ite_mul]

theorem inverse_mul (X : Matrix (J → C) (J → C) ℝ) (b a : J → C) :
    (D.physicalᵀ * X) b a = X (D.advance b) a := by
  simp [Matrix.mul_apply, physical, ite_mul]

theorem mul_inverse (X : Matrix (J → C) (J → C) ℝ) (b a : J → C) :
    (X * D.physicalᵀ) b a = X b (D.advance.symm a) := by
  simp [Matrix.mul_apply, physical, ← Equiv.eq_symm_apply, mul_ite]

theorem shift_inverse : D.physical * D.physicalᵀ = 1 := by
  ext b a
  rw [mul_inverse, Matrix.one_apply]
  simp [physical, eq_comm]

theorem inverse_shift : D.physicalᵀ * D.physical = 1 := by
  ext b a
  rw [inverse_mul, Matrix.one_apply]
  simp [physical, eq_comm]

theorem shift_power (n : ℕ) (b a : J → C) :
    (D.physical^n) b a = if (D.advance^n) a = b then 1 else 0 := by
  induction n generalizing a with
  | zero => simp [Matrix.one_apply, eq_comm]
  | succ n ih => rw [pow_succ, D.mul_shift, ih, pow_succ, Equiv.Perm.mul_apply]

omit [DecidableEq J] in
theorem simultaneous (r : ℝ) (b a : J → C) :
    D.T r (D.advance b) (D.advance a) = D.T r b a := by
  unfold T row
  conv_rhs => rw [← Equiv.prod_comp D.next]
  simp only [D.transport]

theorem T_shift (r : ℝ) : D.physical * D.T r = D.T r * D.physical := by
  ext b a
  rw [shift_mul, mul_shift, ← D.simultaneous r (D.advance.symm b), Equiv.apply_symm_apply]

theorem T_inverse (r : ℝ) : D.physicalᵀ * D.T r = D.T r * D.physicalᵀ := by
  ext b a
  rw [inverse_mul, mul_inverse, ← D.simultaneous r b (D.advance.symm a), Equiv.apply_symm_apply]

theorem T_transpose {r t : ℝ} (hrt : q C * r * t = 1) :
    (D.T r)ᵀ = (q C * r^2)^Fintype.card J • (D.physicalᵀ * D.T t) := by
  ext b a
  rw [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, inverse_mul]
  unfold T row
  simp only [prod_mul_distrib, D.transport]
  rw [Equiv.prod_comp D.next (fun i => 1 + q C * t * δ (a i) (b i))]
  rw [← prod_mul_distrib, ← prod_mul_distrib, ← card_univ, ← prod_const, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [δ_symm (b i), δ_symm (D.advance b i)]
  have h₁ : δ (a i) (b i) + r = r * (1 + q C * t * δ (a i) (b i)) := by
    linear_combination -δ (a i) (b i) * hrt
  have h₂ : 1 + q C * r * δ (a i) (D.advance b i) =
      q C * r * (δ (a i) (D.advance b i) + t) := by
    linear_combination -hrt
  rw [h₁, h₂]
  ring

theorem T_commute_transpose [Nonempty C] {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t) :
    (D.T r)ᵀ * D.T t = D.T t * (D.T r)ᵀ := by
  have hq : 0 < q C := Nat.cast_pos.mpr Fintype.card_pos
  have hp : 0 < q C * r := by positivity
  rw [D.T_transpose (mul_inv_cancel₀ hp.ne'), Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_assoc, D.T_commute ht (inv_nonneg.mpr hp.le), ← Matrix.mul_assoc, D.T_inverse,
    Matrix.mul_assoc]

end Quench.Potts.Twist
