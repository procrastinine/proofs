module

public import Quench.Potts.Twist.Marks
public import Quench.Matrices.GramWindow

/-!
# The physical square transfer at the self-dual point

For any number of colours the isotropic row pair is a Gram matrix
up to a common positive scalar. Its largest eigenvalue is explicitly
the squared vacuum growth, with the same scalar. The scalar is left
free so it can be fixed by the bulk normalization.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.SpinTorus

open Matrix

variable {C : Type*} [Fintype C] [DecidableEq C] {n : ℕ} {a r : ℝ}

def transfer (C : Type*) [Fintype C] [DecidableEq C] (n : ℕ) (a r : ℝ) :=
  (Twist.plain C (finRotate n)).square a (a*r)

theorem transfer_eq (C : Type*) [Fintype C] [DecidableEq C] (n : ℕ) (a r : ℝ) :
    transfer C n a r =
      (a^(2*n))^2 • (shift (finRotate n) * (T (C := C) (finRotate n) r)^2) := by
  have h := (Twist.plain C (finRotate n)).square_scale 1 r a
  rw [mul_one, Twist.square_real, Twist.plain_physical_transpose, Twist.plain_T,
    Fintype.card_fin] at h
  exact h

theorem transfer_gram_eq (n : ℕ) (a : ℝ) (hq : q C * r^2 = 1) :
    transfer C n a r =
      (a^(2*n))^2 • ((T (C := C) (finRotate n) r)ᵀ * T (finRotate n) r) := by
  have h := (Twist.plain C (finRotate n)).T_transpose
    (show q C * r * r = 1 by rwa [mul_assoc, ← sq])
  rw [hq, one_pow, one_smul, Twist.plain_T, Twist.plain_physical_transpose] at h
  rw [transfer_eq, h, mul_assoc, sq (T _ _)]

theorem gram (n : ℕ) (a : ℝ) (hq : q C * r^2 = 1) :
    Heat.Gram (transfer C n a r) := by
  refine ⟨Fin n → C, inferInstance, a^(2*n) • (T (finRotate n) r)ᵀ, ?_⟩
  rw [transfer_gram_eq n a hq, transpose_smul, transpose_transpose, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, sq]

theorem transfer_nonneg (n : ℕ) (a : ℝ) (hq : q C * r^2 = 1) (hr : 0 < r)
    (x y : Fin n → C) : 0 ≤ transfer C n a r x y := by
  rw [transfer_gram_eq n a hq, Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg (sq_nonneg _) (sum_nonneg fun i _ =>
    mul_nonneg (T_pos _ hr i x).le (T_pos _ hr i y).le)

variable [Nonempty C] (Ω : Vacuum (finRotate n) C)

def vacuum (a r : ℝ) := (a^(2*n) * Ω.growth r)^2

theorem vacuum_pos (ha : 0 < a) (hr : 0 < r) : 0 < vacuum Ω a r :=
  pow_pos (mul_pos (pow_pos ha _) (Ω.growth_pos hr)) _

theorem transfer_eigen (a : ℝ) (hr : 0 < r) :
    transfer C n a r *ᵥ Ω.x = vacuum Ω a r • Ω.x := by
  rw [transfer_eq, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    Heat.eigen_power (Ω.right hr.le), Matrix.mulVec_smul, Ω.shift_invariant,
    smul_smul, vacuum, mul_pow]

theorem transfer_largest (a : ℝ) (hq : q C * r^2 = 1) (hr : 0 < r) (i : Fin n → C) :
    (gram n a hq).root i ≤ vacuum Ω a r := by
  have he := transfer_eigen Ω a hr
  have he' := (gram n a hq).symmetric
  have h := Perron.form_bound (transfer_nonneg n a hq hr) Ω.pos he
    (by rw [he']; exact he) ((gram n a hq).unit i)
  rwa [(gram n a hq).eigen, dotProduct_smul, smul_eq_mul, (gram n a hq).norm,
    mul_one, mul_one] at h

end Quench.Potts.SpinTorus
