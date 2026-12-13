module

public import Quench.Potts.Twist.Shift
public import Quench.Matrices.PottsHeat

/-!
# A seam in the quantum Hamiltonian

Only the diagonal bond uses the transported neighbour. The transverse
one-site matrix is unchanged. This is the derivative of the elementary
row at zero, so the same short-time limit gives the heat kernel.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Twist

open Filter Matrix NormedSpace Topology

variable {J C : Type*} [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
  (D : Twist J C)

def H : Matrix (J → C) (J → C) ℝ :=
  fun b a => ∑ i, ((2 - q C * δ (a i) (D.advance a i)) * δ b a - recolour i b a)

def G : Matrix (J → C) (J → C) ℝ := (2 * Fintype.card J : ℝ) • 1 - D.H

def heat (E t : ℝ) := exp (t • (E • (1 : Matrix (J → C) (J → C) ℝ) - D.H))

theorem plain_H (C : Type*) [Fintype C] [DecidableEq C] (s : Equiv.Perm J) :
    (plain C s).H = Potts.H s := rfl

theorem plain_heat (C : Type*) [Fintype C] [DecidableEq C] (s : Equiv.Perm J) (E t : ℝ) :
    (plain C s).heat E t = Potts.heat s E t := rfl

theorem heat_unshifted (t : ℝ) : D.heat 0 t = exp ((-t) • D.H) := by simp [heat]

theorem G_apply (b a : J → C) :
    D.G b a = ∑ i, (recolour i b a + q C * δ (a i) (D.advance a i) * δ b a) := by
  rw [G, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  change 2 * ↑(Fintype.card J) * δ b a - (∑ i : J, _) = _
  rw [show 2 * ↑(Fintype.card J) * δ b a = ∑ _i : J, (2 * δ b a) by
        simp only [sum_const, card_univ, nsmul_eq_mul]; ring, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem H_transpose : D.Hᵀ = D.H := by
  ext b a
  rw [Matrix.transpose_apply]
  apply sum_congr rfl
  intro i _
  have h : recolour i a b = recolour i b a := prod_congr rfl fun _ _ => δ_symm _ _
  by_cases he : a = b
  · subst a
    rfl
  simp [δ, h, he, Ne.symm he]

omit [DecidableEq J] in
theorem T_zero : D.T 0 = 1 := by
  ext b a
  simp only [T, row, mul_zero, zero_mul, mul_one, add_zero, prod_delta, Matrix.one_apply]
  rfl

theorem T_deriv (b a : J → C) : HasDerivAt (fun r => D.T r b a) (D.G b a) 0 := by
  have he (i : J) :
      HasDerivAt (fun r => (δ (a i) (b i) + r) * (1 + q C * r * δ (D.advance a i) (b i)))
        (1 + δ (a i) (b i) * (q C * δ (D.advance a i) (b i))) 0 := by
    have h := hasDerivAt_id' (0 : ℝ)
    simpa using (h.const_add (δ (a i) (b i))).fun_mul
      (((h.const_mul (q C)).mul_const (δ (D.advance a i) (b i))).const_add 1)
  have h := HasDerivAt.fun_finsetProd (u := univ) (fun i _ => he i)
  simp only [add_zero, mul_zero, zero_mul, mul_one, smul_eq_mul] at h
  rw [G_apply]
  convert h using 1
  · rfl
  refine sum_congr rfl fun i _ => ?_
  have heq : δ (a i) (b i) * (∏ j ∈ univ.erase i, δ (a j) (b j)) = δ b a :=
    (mul_prod_erase _ (fun j => δ (a j) (b j)) (mem_univ i)).trans (prod_delta a b)
  unfold recolour
  by_cases hab : b = a
  · subst b
    rw [δ_symm (D.advance a i) (a i)]
    linear_combination -q C * δ (a i) (D.advance a i) * heq
  have hn : δ b a = 0 := by simp [δ, hab]
  rw [hn] at heq ⊢
  linear_combination -q C * δ (D.advance a i) (b i) * heq

theorem heat_symm (E t : ℝ) : (D.heat E t)ᵀ = D.heat E t := by
  unfold heat
  rw [← Matrix.exp_transpose, transpose_smul, transpose_sub, transpose_smul, transpose_one,
    D.H_transpose]

variable [Nonempty C]

theorem heat_limit (E t : ℝ) :
    Tendsto (fun n : ℕ => Real.exp (t * (E - 2 * Fintype.card J)) •
      (D.T (t/n)^n)) atTop (𝓝 (D.heat E t)) := by
  have he : t • (E • (1 : Matrix (J → C) (J → C) ℝ) - D.H) =
      (t * (E - 2 * Fintype.card J)) • (1 : Matrix (J → C) (J → C) ℝ) + t • D.G := by
    rw [G, ← smul_smul, ← smul_add, sub_smul, sub_add_sub_cancel]
  rw [heat, he, Heat.add_identity]
  exact tendsto_const_nhds.smul (Heat.matrix_limit D.T_zero D.T_deriv t)

theorem heat_nonneg (E : ℝ) {t : ℝ} (ht : 0 ≤ t) (a b : J → C) :
    0 ≤ D.heat E t a b := by
  have h := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (D.heat_limit E t) a) b
  refine ge_of_tendsto' h fun n => ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  refine mul_nonneg (Real.exp_pos _).le (Matrix.pow_apply_nonneg ?_ _ _ _)
  intro x y
  have hd : 0 ≤ t / (n : ℝ) := by positivity
  have hq : 0 ≤ q C := Nat.cast_nonneg _
  exact prod_nonneg fun _ _ => mul_nonneg (add_nonneg (δ_nonneg _ _) hd)
    (add_nonneg zero_le_one (mul_nonneg (mul_nonneg hq hd) (δ_nonneg _ _)))

end Quench.Potts.Twist
