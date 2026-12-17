import Kpz.YangianCorrected.Samples
import Mathlib.Basic.Complex.Basic

/-!
# Ordinary spin coordinates

For Cartesian spin components the level-one generator is `-i Z`. In
particular the coproduct established in doubled coordinates has precisely
the normalization of the ordered sum of cross products.
-/

noncomputable section
namespace Kpz.Yangian.Corrected

open Axis Finset Complex
attribute [local instance 100] LieRing.ofAssociativeRing
variable {ι A : Type*} [Ring A] [Algebra ℂ A]

abbrev Cartesian (A : Type*) := Fin 3 → A

namespace Cartesian

variable {q j : Cartesian A}

/-- Vector transformation under the Cartesian spin generators. -/
structure Vector (q j : Cartesian A) : Prop where
  xx : ⁅q 0, j 0⁆ = 0
  xy : ⁅q 0, j 1⁆ = I • j 2
  xz : ⁅q 0, j 2⁆ = -(I • j 1)
  yx : ⁅q 1, j 0⁆ = -(I • j 2)
  yy : ⁅q 1, j 1⁆ = 0
  yz : ⁅q 1, j 2⁆ = I • j 0
  zx : ⁅q 2, j 0⁆ = I • j 1
  zy : ⁅q 2, j 1⁆ = -(I • j 0)
  zz : ⁅q 2, j 2⁆ = 0

theorem vector_self (a : ⁅q 0,q 1⁆ = I • q 2) (b : ⁅q 1,q 2⁆ = I • q 0)
    (c : ⁅q 2,q 0⁆ = I • q 1) : Vector q q :=
  ⟨lie_self _, a, by rw [← lie_skew, c], by rw [← lie_skew, a], lie_self _, b, c,
    by rw [← lie_skew, b], lie_self _⟩

/-- The raising, lowering and Cartan components. -/
def basis (q : Cartesian A) : Triple A
  | e => q 0 + I • q 1
  | f => q 0 - I • q 1
  | h => q 2 + q 2

def level (Z : Cartesian A) : Triple A := (-I) • basis Z

def double (Z : Cartesian A) : Triple A := level Z + level Z

theorem Vector.basis_cov (v : Vector q j) : Covariant (basis q) (basis j) := by
  constructor <;>
    simp only [basis, add_lie, sub_lie, lie_add, lie_sub, comm_smul, smul_commutator,
      v.xx, v.xy, v.xz, v.yx, v.yy, v.yz, v.zx, v.zy, v.zz, smul_zero,
      smul_add, smul_sub, smul_neg, smul_smul, I_mul_I, neg_one_smul, two_mul] <;> abel

theorem Vector.double_cov (v : Vector q j) : Covariant (basis q) (double j) :=
  (v.basis_cov.smul (-I)).add (v.basis_cov.smul (-I))

theorem basis_apart (v : ∀ a b, ⁅q a,j b⁆ = 0) : Apart (basis q) (basis j) := by
  intro a b
  cases a <;> cases b <;>
    simp only [basis, add_lie, sub_lie, lie_add, lie_sub, comm_smul, smul_commutator,
      v, smul_zero, add_zero, sub_zero]

def cross (q j : Cartesian A) : Cartesian A
  | 0 => q 1 * j 2 - q 2 * j 1
  | 1 => q 2 * j 0 - q 0 * j 2
  | 2 => q 0 * j 1 - q 1 * j 0

theorem double_cross (q j : Cartesian A) :
    double (cross q j) = twist (basis q) (basis j) := by
  ext i
  cases i <;> simp only [double, level, basis, cross, twist, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
    add_mul, mul_add, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, neg_smul,
    smul_add, smul_sub, smul_smul, I_mul_I, one_smul, two_mul] <;> abel

theorem basis_add (q j : Cartesian A) : basis (q+j) = basis q + basis j := by
  ext i
  cases i <;> simp only [basis, Pi.add_apply, smul_add] <;> abel

def basisHom : Cartesian A →+ Triple A where
  toFun := basis
  map_zero' := by ext i; cases i <;> simp [basis]
  map_add' := basis_add

def doubleHom : Cartesian A →+ Triple A where
  toFun := double
  map_zero' := by rw [double, level, show basis (0 : Cartesian A) = 0 from basisHom.map_zero,
    smul_zero, add_zero]
  map_add' q j := by unfold double level; rw [basis_add, smul_add]; abel

theorem basis_sum (s : Finset ι) (u : ι → Cartesian A) :
    basis (∑ i ∈ s, u i) = ∑ i ∈ s, basis (u i) :=
  map_sum basisHom u s

theorem double_sum (s : Finset ι) (u : ι → Cartesian A) :
    double (∑ i ∈ s, u i) = ∑ i ∈ s, double (u i) :=
  map_sum doubleHom u s

theorem residual_iff (S Z : Cartesian A) :
    residual (basis S) (double Z) = 0 ↔
    ⁅⁅level Z e, level Z f⁆, level Z h⁆ =
      (basis S f * level Z e - level Z f * basis S e) * basis S h := by
  rw [double, residual_double]
  have he : ∀ a : A, (8:A) * a = (8:ℂ) • a := by
    intro a
    rw [Algebra.smul_def, map_ofNat]
  rw [he, smul_eq_zero]
  simp only [serre, sub_eq_zero, or_iff_right (show (8:ℂ) ≠ 0 from by norm_num)]

variable [Algebra ℝ A] [SMulCommClass ℂ ℝ A]

theorem basis_smul (q : Cartesian A) (t : ℝ) : basis (t • q) = t • basis q := by
  ext i
  cases i <;> simp only [basis, Pi.smul_apply, smul_comm I t, smul_add, smul_sub]

theorem double_smul (q : Cartesian A) (t : ℝ) : double (t • q) = t • double q := by
  rw [double, level, basis_smul, smul_comm (-I) t, double, level, smul_add]


end Cartesian

end Kpz.Yangian.Corrected

