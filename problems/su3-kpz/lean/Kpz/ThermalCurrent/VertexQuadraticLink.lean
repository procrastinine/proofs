import Kpz.ThermalCurrent.VertexQuadraticStages

/-!
# Components of a Cartan projection

Writing an adjoint tensor as a column of operators gives the
components Eᵃ of a coisometry. Each component transforms as a
vector under the Lie action.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.ThermalRegister.Casimir
open Reduction PairSpectrum

namespace ShortRoot

variable {Z Z' Z'' : Stage G} {B : Rep G (Fin N)} {t : Matrix (Fin N) Unit ℂ}

/-- A coisometric vector operator A → B, expressed in components. -/
structure Transition {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A : Rep G α) (B : Rep G β) where
  E : Fin N → Matrix β α ℂ
  norm : ∑ a, E a * (E a)ᴴ = 1
  vector : ∀ a b, B.T a * E b - E b * A.T a = Complex.I • ∑ c, (G.f a b c:ℂ) • E c

namespace Stage.Link

variable (C : Link B t Z Z')

def down (a : Fin N) : Matrix (Fin Z.n) (Fin Z'.n) ℂ :=
  C.E.submatrix (fun i => (a,i)) id

lemma down_apply (a : Fin N) (i : Fin Z.n) (j : Fin Z'.n) : C.down a i j = C.E (a,i) j :=
  rfl

lemma down_top (a : Fin N) : C.down a * Z'.v = t a () • Z.v := by
  ext i j
  exact congrArg (fun x => x (a,i) j) C.sends

theorem sum_iso : ∑ a, (C.down a)ᴴ * C.down a = 1 := by
  ext i j
  have he := congrArg (fun M => M i j) C.iso
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_prod_type] at he
  simpa only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,down_apply]
    using he

theorem action (a : Fin N) : generators B Z.A a * C.E = C.E * Z'.A.T a := by
  have he := congrArg Matrix.conjTranspose (C.intertwines a)
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Z'.A.herm,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,generators_herm] at he
  exact he.symm

theorem step (a b : Fin N) :
    C.down b * Z'.A.T a = (∑ c, B.T a b c • C.down c) + Z.A.T a * C.down b := by
  ext i j
  have he := congrArg (fun M => M (b,i) j) (C.action a).symm
  change (C.E * Z'.A.T a) (b,i) j = _
  rw [he,generators,joint,Matrix.add_mul,Matrix.add_apply,Matrix.add_apply]
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,kroneckerMap_apply,Matrix.one_apply,
    mul_ite,ite_mul,mul_zero,zero_mul,mul_one,one_mul,sum_ite_eq,sum_ite_irrel,mem_univ,
    ite_true,sum_const_zero,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,down_apply]

variable (hb : IsAdjoint B)
include hb

theorem down_vector (a b : Fin N) :
    Z.A.T a * C.down b - C.down b * Z'.A.T a =
      Complex.I • ∑ c, (G.f a b c:ℂ) • C.down c := by
  rw [C.step,sub_add_cancel_right,← Finset.sum_neg_distrib,Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hb,G.f_anti23,Complex.ofReal_neg,mul_neg,neg_smul,neg_neg,smul_smul]

def transition : Transition Z.A Z'.A where
  E a := (C.down a)ᴴ
  norm := by simp only [conjTranspose_conjTranspose,C.sum_iso]
  vector a b := by
    have he := congrArg Matrix.conjTranspose (C.down_vector hb a b)
    simp only [conjTranspose_sub,conjTranspose_mul,Z.A.herm,Z'.A.herm,conjTranspose_smul,
      conjTranspose_sum,Complex.star_def,Complex.conj_I,Complex.conj_ofReal,neg_smul] at he
    rw [← neg_sub,he,neg_neg]

end Stage.Link
end ShortRoot
end Kpz.ThermalCurrent
