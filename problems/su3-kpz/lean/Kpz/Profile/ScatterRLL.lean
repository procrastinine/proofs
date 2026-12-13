import Kpz.Profile.ScatterQuantum

/-!
# Two real spectral parameters suffice for a gate test

Each Lax factor is monic and affine in the common parameter. Equality
at zero and one, for the same intertwiner, determines the linear and
constant coefficients of the two-factor product. Hence the identity at
the complex root follows by algebra.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Kpz.Profile.Scatter

variable {d ι : Type} [Fintype d] [DecidableEq d] [Nonempty d]
  [Fintype ι] [DecidableEq ι] [Nonempty ι] {N : ℝ} {a b : RowLabel}

/-- The auxiliary matrix acts in every physical entry. -/
def Intertwines (U : Matrix ι ι ℂ) (A H : Matrix d d (Matrix ι ι ℂ)) : Prop :=
  ∀ i j, U * A i j = H i j * U

namespace Intertwines

variable {U : Matrix ι ι ℂ} {A B H K : Matrix d d (Matrix ι ι ℂ)}

lemma one (U : Matrix ι ι ℂ) :
    Intertwines U (1 : Matrix d d (Matrix ι ι ℂ)) 1 := by
  intro i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

lemma add (h : Intertwines U A H) (g : Intertwines U B K) :
    Intertwines U (A + B) (H + K) := by
  intro i j
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.mul_add, Matrix.add_mul, h, g]

lemma sub (h : Intertwines U A H) (g : Intertwines U B K) :
    Intertwines U (A - B) (H - K) := by
  intro i j
  rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.mul_sub, Matrix.sub_mul, h, g]

lemma smul (c : ℂ) (h : Intertwines U A H) :
    Intertwines U (c • A) (c • H) := by
  intro i j
  rw [Matrix.smul_apply, Matrix.smul_apply, Matrix.mul_smul, Matrix.smul_mul, h]

end Intertwines

variable {U : Matrix ι ι ℂ} {A : Rectangle ι d N a} {B : Rectangle ι d N b}

/-- RLL at two common spectral shifts. -/
structure RLL (U : Matrix ι ι ℂ) (A : Rectangle ι d N a) (B : Rectangle ι d N b) : Prop where
  zero : Intertwines U (A.factor 0 * B.factor 0) (B.factor 0 * A.factor 0)
  one : Intertwines U (A.factor 1 * B.factor 1) (B.factor 1 * A.factor 1)

lemma quantum_expansion (A : Rectangle ι d N a) (B : Rectangle ι d N b) (z : ℂ) :
    A.factor z * B.factor z = (z ^ 2) • (1 : Matrix d d (Matrix ι ι ℂ)) +
      z • (B.factor 0 + A.factor 0) + A.factor 0 * B.factor 0 := by
  rw [A.factor_linear z, B.factor_linear z, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_smul,
    Matrix.mul_one, smul_smul, sq, smul_add]
  abel

lemma RLL.slope (h : RLL U A B) :
    Intertwines U (B.factor 0 + A.factor 0) (B.factor 0 + A.factor 0) := by
  have hc := (h.one.sub h.zero).sub (Intertwines.one (d := d) U)
  rw [quantum_expansion A B 1, quantum_expansion B A 1, one_pow, one_smul, one_smul,
    one_smul, add_sub_cancel_right, add_sub_cancel_right, add_sub_cancel_left,
    add_sub_cancel_left, add_comm (A.factor 0) (B.factor 0)] at hc
  exact hc

theorem RLL.all (h : RLL U A B) (z : ℂ) :
    Intertwines U (A.factor z * B.factor z) (B.factor z * A.factor z) := by
  rw [quantum_expansion, quantum_expansion B A, add_comm (A.factor 0) (B.factor 0)]
  exact (((Intertwines.one U).smul (z ^ 2)).add (h.slope.smul z)).add h.zero

end Kpz.Profile.Scatter
