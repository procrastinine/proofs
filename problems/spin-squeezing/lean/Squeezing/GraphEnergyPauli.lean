module

public import Squeezing.GraphEnergyRow
public import Squeezing.WardCommutator

@[expose] public section

/-!
# A one-site Pauli estimate with noncommuting fields

For the sum of three products of a Pauli matrix and its field, squaring
exposes exactly three field commutators. Equality in the diagonal part
is essential for retaining the spin length one half.
-/

noncomputable section
namespace Squeezing.GraphEnergy
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open scoped InnerProductSpace

open CollectiveTraces QuarticThermal

variable {N : ℕ} {A B : Single}

def term (A : Single) (T : Mat N) (i : Fin N) :=
  localOp A i * row A (off T i)

def pauliRow (x y z : Mat N) (i : Fin N) :=
  term X x i + term Y y i + term Z z i

theorem term_star (ha : Axis A) (T : Mat N) (i : Fin N) :
    star (term A T i) = term A T i := by
  rw [term,star_mul (localOp A i) (row A (off T i)),ha.row_star,ha.pauli_star,
    (row_commute A A T i).eq]

theorem pauliRow_star (x y z : Mat N) (i : Fin N) :
    star (pauliRow x y z i) = pauliRow x y z i := by
  rw [pauliRow,star_add (term X x i + term Y y i) (term Z z i),
    star_add (term X x i) (term Y y i),term_star x_axis,term_star y_axis,term_star z_axis]

theorem term_product (A B : Single) (x y : Mat N) (i : Fin N) :
    term A x i * term B y i =
      localOp A i * localOp B i * (row A (off x i) * row B (off y i)) := by
  rw [term,term,←mul_assoc,mul_assoc (localOp A i) _ (localOp B i),
    ←(row_commute B A x i).eq]
  simp only [mul_assoc]

theorem term_square (ha : Axis A) (x : Mat N) (i : Fin N) :
    term A x i * term A x i = row A (off x i) * row A (off x i) := by
  rw [term_product,ha.square,one_mul]

theorem term_cross (h : Anticommute A B) (x y : Mat N) (i : Fin N) :
    term A x i * term B y i + term B y i * term A x i =
      localOp A i * localOp B i *
        (row A (off x i) * row B (off y i) - row B (off y i) * row A (off x i)) := by
  rw [term_product,term_product,h i,neg_mul (localOp A i * localOp B i)
    (row B (off y i) * row A (off x i)),mul_sub]
  abel

theorem term_cross_bound (ha : Axis A) (hb : Axis B) (h : Anticommute A B)
    (x y : Mat N) (i : Fin N) (v : Space N) :
    expval (term A x i * term B y i + term B y i * term A x i) v ≤
      (rowSq x i + rowSq y i)/4 * ‖v‖^2 := by
  rw [term_cross h]
  refine (Ward.form_bound _ _).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  refine (norm_mul_le _ _).trans (le_trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
    (off_commutator_norm ha hb x y i))
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (ha.norm i)).trans
    (hb.norm i))

theorem three_squares (D E F : Op N) :
    (D+E+F)*(D+E+F) =
      D*D + E*E + F*F + (D*E+E*D) + (E*F+F*E) + (F*D+D*F) := by
  simp only [add_mul,mul_add]
  abel

theorem square_form {D : Op N} (h : star D = D) (v : Space N) :
    expval (D*D) v = ‖D v‖^2 :=
  Ward.expval_square (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp h) v

theorem pauli_square (x y z : Mat N) (i : Fin N) (v : Space N) :
    ‖pauliRow x y z i v‖^2 ≤ ‖row X (off x i) v‖^2 +
      ‖row Y (off y i) v‖^2 + ‖row Z (off z i) v‖^2 +
      (rowSq x i + rowSq y i + rowSq z i)/2 * ‖v‖^2 := by
  rw [←square_form (pauliRow_star x y z i),pauliRow,three_squares,term_square x_axis,
    term_square y_axis,term_square z_axis,form_add,form_add,form_add,form_add,form_add,
    square_form (x_axis.row_star _),square_form (y_axis.row_star _),
    square_form (z_axis.row_star _)]
  linarith only [term_cross_bound x_axis y_axis xy_anti x y i v,
    term_cross_bound y_axis z_axis yz_anti y z i v,
    term_cross_bound z_axis x_axis zx_anti z x i v]

end Squeezing.GraphEnergy
