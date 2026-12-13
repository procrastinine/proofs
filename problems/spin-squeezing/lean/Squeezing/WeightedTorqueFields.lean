module

public import Squeezing.GraphEnergySharpTorque
public import Squeezing.GraphEnergyRegular

@[expose] public section

/-!
# Fields associated with the nonuniform coupling

For a symmetric coupling matrix, the sum of all squared local fields
is a quadratic spin interaction with the squared spatial matrix.
The associated quadratic form also includes the vector norm.
-/

noncomputable section
namespace Squeezing.WeightedTorque

open ChainOperators GuardHilbert GraphEnergy HybridCasimir SpinTraces OAT
open GraphDynamics TowerIdentity
open Finset
open scoped InnerProductSpace

variable {N : ℕ} {W P : Mat N} {A B C : Single} {T : Op N} {a b : ℝ}

def direction : Fin 3 → Single := ![X,Y,Z]

theorem direction_axis (i : Fin 3) : Axis (direction i) := by
  fin_cases i
  · exact x_axis
  · exact y_axis
  · exact z_axis

def fields (W : Mat N) (i : Fin 3 × Fin N) : Op N := row (direction i.1) (W i.2)

def D (W : Mat N) : Op N := 1 + V (W^2) (W^2) (W^2)

def fieldForm (W : Mat N) (v : Space N) := ‖v‖^2 + ∑ i, ‖fields W i v‖^2

theorem fields_star (W : Mat N) (i : Fin 3 × Fin N) : star (fields W i) = fields W i :=
  (direction_axis i.1).row_star (W i.2)

theorem fieldForm_eq (W : Mat N) (v : Space N) :
    fieldForm W v = ‖v‖^2 +
      ((∑ i, ‖row X (W i) v‖^2) + (∑ i, ‖row Y (W i) v‖^2) + (∑ i, ‖row Z (W i) v‖^2)) := by
  rw [fieldForm,Fintype.sum_prod_type,Fin.sum_univ_three]
  rfl

theorem expval_D (hs : W.IsSymm) (v : Space N) :
    expval (D W) v = ‖v‖^2 + ∑ i, ‖fields W i v‖^2 := by
  change expval (D W) v = fieldForm W v
  rw [D,QuarticThermal.form_add,eval_one,evaluate,component_norms x_axis hs,
    component_norms y_axis hs,component_norms z_axis hs,fieldForm_eq]

theorem form_norm (W : Mat N) (v : Space N) : ‖v‖^2 ≤ fieldForm W v :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

theorem form_nonneg (W : Mat N) (v : Space N) : 0 ≤ fieldForm W v :=
  (sq_nonneg _).trans (form_norm W v)

theorem form_row (W : Mat N) (h : Axis A) (v : Space N) :
    (∑ i, ‖row A (W i) v‖^2) ≤ fieldForm W v := by
  rw [fieldForm_eq]
  have hp (B : Single) : 0 ≤ ∑ i, ‖row B (W i) v‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  rcases h with rfl | rfl | rfl <;> linarith only [hp X,hp Y,hp Z,sq_nonneg ‖v‖]

structure Profile (W : Mat N) : Prop where
  symm : W.IsSymm
  rows : ∀ i, ∑ j, |W i j| ≤ 2
  diagonal : ∑ i, (W i i)^2 ≤ 1

theorem profile (hn : 0 < N) (h : Regular P 0) : Profile (P - uniform N) := by
  refine ⟨h.symm.sub (uniform_symm N),fun i => ?_,?_⟩
  · refine le_trans (b:=∑ j, (P i j + uniform N i j)) (sum_le_sum fun j _ => ?_) ?_
    · rw [Matrix.sub_apply]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (h.nonneg le_rfl _ _),uniform_apply,abs_of_nonneg (by positivity)]
    rw [sum_add_distrib,h.rows,uniform_rows hn]
    norm_num
  · have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
    simp only [Matrix.sub_apply,h.hollow,uniform_apply,zero_sub,neg_sq,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul]
    rw [sq,←mul_assoc,mul_inv_cancel₀ (show (N:ℝ) ≠ 0 by positivity),one_mul]
    exact inv_le_one_of_one_le₀ hN

theorem Profile.row_norm (h : Profile W) (ha : Axis A) (i : Fin N) :
    ‖row A (W i)‖ ≤ 1 := by
  rw [row]
  refine (norm_sum_le _ _).trans (le_trans (b:=∑ j, |W i j| * (1/2)) (sum_le_sum fun j _ => ?_) ?_)
  · rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (ha.site_norm j) (abs_nonneg _)
  rw [←sum_mul]
  linarith only [h.rows i]

theorem Profile.diag_abs (h : Profile W) (i : Fin N) : |W i i| ≤ 1 := by
  have hh := (single_le_sum (f:=fun j => (W j j)^2) (fun _ _ => sq_nonneg _)
    (mem_univ i)).trans h.diagonal
  nlinarith only [sq_abs (W i i),sq_nonneg (|W i i|-1),hh]

end Squeezing.WeightedTorque
