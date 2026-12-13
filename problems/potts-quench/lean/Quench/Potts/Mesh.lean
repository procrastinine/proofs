module

public import Quench.Matrices.HeatProduct
public import Quench.Potts.Vacuum

/-!
# Two short steps for the critical Potts chain

On a rectangular time mesh the horizontal edge odds are qd and the
vertical odds are 1/d. After multiplying by d for each vertical edge,
the row has the same infinitesimal generator as the diagonal transfer
T. Both products converge to the same heat operator with its scalar
energy shift.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts

open Filter Topology Matrix NormedSpace
variable {C J : Type*} [Fintype C] [DecidableEq C] [Fintype J] [DecidableEq J]

/-- One rectangular step, with the horizontal bonds on the second row. -/
def rectangle (s : Equiv.Perm J) (d : ℝ) : Matrix (J → C) (J → C) ℝ :=
  fun b a => ∏ i, (δ (a i) (b i) + d) * (1 + q C * d * δ (a (s i)) (a i))

omit [DecidableEq J] in
theorem rectangle_zero (s : Equiv.Perm J) : rectangle (C := C) s 0 = 1 := by
  ext b a
  simp only [rectangle, add_zero, mul_zero, zero_mul, mul_one, prod_delta, Matrix.one_apply]
  rfl

omit [DecidableEq J] in
theorem rectangle_pos (s : Equiv.Perm J) {d : ℝ} (hd : 0 < d) (b a : J → C) :
    0 < rectangle s d b a := by
  have hq : 0 ≤ q C := Nat.cast_nonneg _
  exact prod_pos fun _ _ => mul_pos (add_pos_of_nonneg_of_pos (δ_nonneg _ _) hd)
    (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (mul_nonneg hq hd.le) (δ_nonneg _ _)))

omit [Fintype J] [DecidableEq J] in
private theorem rectangle_factor (a b c : C) :
    HasDerivAt (fun d => (δ a b + d) * (1 + q C * d * δ c a))
      (1 + δ a b * (q C * δ c a)) 0 := by
  have h := hasDerivAt_id' (0 : ℝ)
  simpa using (h.const_add (δ a b)).fun_mul
    (((h.const_mul (q C)).mul_const (δ c a)).const_add 1)

theorem rectangle_deriv (s : Equiv.Perm J) (b a : J → C) :
    HasDerivAt (fun d => rectangle s d b a) (G s b a) 0 := by
  have h := HasDerivAt.fun_finsetProd (u := univ)
    (fun i _ => rectangle_factor (a i) (b i) (a (s i)))
  simp only [add_zero, mul_zero, zero_mul, mul_one, smul_eq_mul] at h
  rw [G_apply]
  convert h using 1
  · rfl
  refine sum_congr rfl fun i _ => ?_
  have he : δ (a i) (b i) * (∏ j ∈ univ.erase i, δ (a j) (b j)) = δ b a :=
    (mul_prod_erase _ (fun j => δ (a j) (b j)) (mem_univ i)).trans (prod_delta a b)
  unfold recolour
  rw [δ_symm (a (s i)) (a i)]
  linear_combination -q C * δ (a i) (a (s i)) * he

/-- The generator G equals twice the number of sites minus H. -/
def rawHeat (s : Equiv.Perm J) (t : ℝ) : Matrix (J → C) (J → C) ℝ :=
  exp (t • G s)

variable [Nonempty C]

theorem rectangle_limit (s : Equiv.Perm J) (t : ℝ) :
    Tendsto (fun n : ℕ => rectangle s (t/n) ^ n) atTop (𝓝 (rawHeat (C := C) s t)) :=
  Heat.matrix_limit (rectangle_zero s) (rectangle_deriv s) t

theorem diagonal_limit (s : Equiv.Perm J) (t : ℝ) :
    Tendsto (fun n : ℕ => T s (t/n) ^ n) atTop (𝓝 (rawHeat (C := C) s t)) :=
  Heat.matrix_limit (T_zero s) (T_deriv s) t

theorem rawHeat_nonneg (s : Equiv.Perm J) {t : ℝ} (ht : 0 ≤ t) (a b : J → C) :
    0 ≤ rawHeat s t a b := by
  have h := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (rectangle_limit (C := C) s t) a) b
  refine ge_of_tendsto' h fun n => Matrix.pow_apply_nonneg ?_ _ _ _
  intro x y
  rcases (show 0 ≤ t / (n : ℝ) from by positivity).eq_or_lt with hz|hp
  · rw [← hz, rectangle_zero, Matrix.one_apply]
    split <;> simp
  · exact (rectangle_pos s hp x y).le

omit [Nonempty C] in
theorem rawHeat_symm (s : Equiv.Perm J) (t : ℝ) :
    (rawHeat (C := C) s t)ᵀ = rawHeat s t := by
  unfold rawHeat
  rw [← Matrix.exp_transpose, transpose_smul, G_transpose]

omit [Nonempty C] in
theorem rawHeat_add (s : Equiv.Perm J) (t u : ℝ) :
    rawHeat (C := C) s (t + u) = rawHeat s t * rawHeat s u := by
  unfold rawHeat
  rw [add_smul, Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_right u).smul_left t)]

end Quench.Potts
