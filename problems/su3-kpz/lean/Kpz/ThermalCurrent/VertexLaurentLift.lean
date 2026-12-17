import Kpz.ThermalCurrent.VertexLaurentOrder

/-!
# Polynomial words on two sets of registers

We keep the old matrices and the fresh matrices in independent
tensor factors. A unitary interchange acts on both. The moment bound
is unchanged when we conjugate a letter before using it in a
noncommuting product.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Profile
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent.Laurent

universe u

variable {I : Type u} {α β : I → Type}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] [∀ i, Nonempty (β i)]
    {d N k l n m p : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Lax Kpz.ThermalTransport.Auxiliary


abbrev Pair (α β : I → Type) : I → Type := fun i => α i × β i

def left (β : I → Type) [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] :
    Family α →ₐ[ℂ] Family (Pair α β) where
  toFun X i := auxHom (α i) (β i) (X i)
  map_zero' := funext fun _ => map_zero _
  map_one' := funext fun _ => map_one _
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_mul' _ _ := funext fun _ => map_mul _ _ _
  commutes' z := funext fun i => (auxHom (α i) (β i)).commutes z

def right (α : I → Type) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] :
    Family β →ₐ[ℂ] Family (Pair α β) where
  toFun Y i := siteHom (α i) (β i) (Y i)
  map_zero' := funext fun _ => map_zero _
  map_one' := funext fun _ => map_one _
  map_add' _ _ := funext fun _ => map_add _ _ _
  map_mul' _ _ := funext fun _ => map_mul _ _ _
  commutes' z := funext fun i => (siteHom (α i) (β i)).commutes z

def dagger (X : Family α) : Family α := fun i => (X i)ᴴ

lemma dagger_mul (X Y : Family α) : dagger (X*Y) = dagger Y * dagger X :=
  funext fun _ => conjTranspose_mul _ _

lemma dagger_add (X Y : Family α) : dagger (X+Y) = dagger X + dagger Y :=
  funext fun _ => conjTranspose_add _ _

lemma dagger_sub (X Y : Family α) : dagger (X-Y) = dagger X - dagger Y :=
  funext fun _ => conjTranspose_sub _ _

lemma dagger_dagger (X : Family α) : dagger (dagger X) = X :=
  funext fun _ => conjTranspose_conjTranspose _

lemma left_star (X : Family α) : dagger (left β X) = left β (dagger X) :=
  funext fun _ => conjTranspose_auxHom _

lemma right_star (X : Family β) : dagger (right α X) = right α (dagger X) :=
  funext fun _ => conjTranspose_siteHom _

lemma commute (X : Family α) (Y : Family β) : Commute (left β X) (right α Y) := by
  apply funext
  intro i
  change (X i ⊗ₖ 1) * (1 ⊗ₖ Y i) = (1 ⊗ₖ Y i) * (X i ⊗ₖ 1)
  rw [← mul_kronecker_mul,← mul_kronecker_mul,Matrix.mul_one,Matrix.mul_one,
    Matrix.one_mul,Matrix.one_mul]

lemma Order.left {X : Family α} {ε : Scale I} (hx : Order ε k X) :
    Order ε k (Laurent.left β X) := by
  refine hx.map (fun i => auxHom (α i) (β i)) (fun _ _ => (conjTranspose_auxHom _).symm) ?_
  intro i Z
  change ntr (Z ⊗ₖ (1:Mat (β i))) = _
  rw [ntr_kronecker,ntr_one,mul_one]

lemma Order.right {Y : Family β} {ε : Scale I} (hy : Order ε k Y) :
    Order ε k (Laurent.right α Y) := by
  refine hy.map (fun i => siteHom (α i) (β i)) (fun _ _ => (conjTranspose_siteHom _).symm) ?_
  intro i Z
  change ntr ((1:Mat (α i)) ⊗ₖ Z) = _
  rw [ntr_kronecker,ntr_one,one_mul]

structure Exchange (α β : I → Type)
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)] where
  U : Family (Pair α β)
  unit : dagger U * U = 1
  inverse : U * dagger U = 1

namespace Exchange

variable (M : Exchange α β)

def act : Family (Pair α β) →ₐ[ℂ] Family (Pair α β) where
  toFun X := M.U * X * dagger M.U
  map_add' X Y := by rw [mul_add,add_mul]
  map_zero' := by rw [mul_zero,zero_mul]
  map_one' := by rw [mul_one,M.inverse]
  map_mul' X Y := by simp only [mul_assoc,← mul_assoc (dagger M.U) M.U,M.unit,one_mul]
  commutes' z := by rw [← Algebra.commutes z M.U, mul_assoc,M.inverse,mul_one]

lemma act_apply (X : Family (Pair α β)) : M.act X = M.U * X * dagger M.U := rfl

lemma act_star (X : Family (Pair α β)) : dagger (M.act X) = M.act (dagger X) := by
  rw [act_apply,dagger_mul,dagger_mul,dagger_dagger,act_apply,mul_assoc]

lemma order {X : Family (Pair α β)} {ε : Scale I} (hx : Order ε k X) :
    Order ε k (M.act X) := by
  have hu : Uniform M.U := by
    refine ⟨1,zero_le_one,fun i => le_of_eq ?_⟩
    exact norm_unitary (congrFun M.unit i)
  exact (((hu.order ε).mul hx).mul (hu.adjoint.order ε)).mono (by omega)

end Exchange
end Kpz.ThermalCurrent.Laurent
