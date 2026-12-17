import Kpz.YangianCorrected.Cartesian

/-!
# Recovering Cartesian spins from a raising and lowering triple
-/

noncomputable section
namespace Kpz.Yangian.Corrected
open Complex Axis
attribute [local instance 100] LieRing.ofAssociativeRing
variable {A : Type*} [Ring A] [Algebra ℂ A]

def axes (q : Triple A) : Cartesian A :=
  ![q e + q f, -(I • (q e - q f)), q h]

def cartesian (q : Triple A) : Cartesian A :=
  fun i => (2:ℂ)⁻¹ • axes q i

theorem cartesian_basis (Q : Cartesian A) :
    cartesian (Cartesian.basis Q) = Q := by
  funext i
  fin_cases i <;> simp [cartesian,axes,Cartesian.basis,smul_smul,I_mul_I] <;> module

theorem basis_cartesian (q : Triple A) :
    Cartesian.basis (cartesian q) = q := by
  funext a
  cases a <;>
    simp only [cartesian,axes,Cartesian.basis,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val,smul_neg,smul_comm I ((2:ℂ)⁻¹)] <;>
    (try simp only [smul_smul,I_mul_I,neg_one_smul]) <;> module

variable {q j : Triple A}

theorem Covariant.coordinates (t : Covariant q j) :
    Cartesian.Vector (cartesian q) (cartesian j) := by
  constructor <;>
    simp only [cartesian,axes,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
      smul_commutator,comm_smul,lie_neg,neg_lie,add_lie,sub_lie,
      lie_add,lie_sub,t.ee,t.ef,t.eh,t.fe,t.ff,t.fh,t.he,t.hf,t.hh,two_mul,smul_add,smul_sub,
      smul_neg,smul_zero,smul_comm I ((2:ℂ)⁻¹)] <;>
    simp only [smul_smul,I_mul_I,neg_one_smul] <;> module

lemma Cartesian.Vector.of_basis {Q Z : Cartesian A}
    (h : Covariant (basis Q) (basis Z)) : Vector Q Z := by
  simpa only [cartesian_basis] using h.coordinates

end Kpz.Yangian.Corrected
