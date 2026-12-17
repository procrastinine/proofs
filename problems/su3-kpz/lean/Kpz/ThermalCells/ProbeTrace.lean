import Kpz.ThermalCells.FundamentalRow

/-!
# Eliminating a probe from a product of two registers

The commutant of the second register is the algebra of the first
register and the physical sites. A normalized partial trace gives
a linear inverse on that subalgebra.
-/

noncomputable section

open Fin.NatCast
open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.Cells

open Periodic

namespace Probe

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {d L : ℕ}

def reorder (α β γ : Type) : ((α × β) × γ) ≃ β × (α × γ) where
  toFun x := (x.1.2,x.1.1,x.2)
  invFun x := ((x.2.1,x.1),x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

def split (α β : Type) [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (d L : ℕ) :=
  reindexAlgEquiv ℂ ℂ (reorder α β (Cfg d L))

lemma split_first (X : PairM α (Cfg d L)) :
    split α β d L (eA2 β X) = siteHom β _ X := by
  ext ⟨b,a,i⟩ ⟨b',a',i'⟩
  change eA2 β X ((a,b),i) ((a',b'),i') = _
  rw [eA2_apply,siteHom_apply,kronecker_apply,Matrix.one_apply,mul_comm]

lemma split_second (Z : Mat β) :
    split α β d L (eB2 α (auxHom β _ Z)) = auxHom β _ Z := by
  ext ⟨b,a,i⟩ ⟨b',a',i'⟩
  change eB2 α (auxHom β (Cfg d L) Z) ((a,b),i) ((a',b'),i') = _
  rw [eB2_apply,auxHom_apply,auxHom_apply,kronecker_apply,kronecker_apply]
  simp only [Matrix.one_apply,Prod.mk.injEq]
  split_ifs <;> simp
  all_goals tauto

def extract : PairM (α × β) (Cfg d L) →ₗ[ℝ] PairM α (Cfg d L) :=
  (ptrAL.restrictScalars ℝ).comp ((split α β d L).toLinearMap.restrictScalars ℝ)

variable [Nonempty β]

lemma recover {X : PairM (α × β) (Cfg d L)}
    (hc : ∀ Z : Mat β, Commute (eB2 α (auxHom β (Cfg d L) Z)) X) :
    eA2 β (extract X) = X := by
  apply (split α β d L).injective
  rw [split_first]
  change siteHom β _ (ptrA (split α β d L X)) = _
  rw [← stdMU_ptr]
  refine MU.ptr_of_comm _ (fun a b => ?_)
  have h := (hc (Matrix.single a b 1)).map (split α β d L).toAlgHom
  rw [AlgEquiv.toAlgHom_apply,split_second] at h
  exact h.symm.eq

lemma first_injective : Function.Injective (eA2 (d := d) (r := L) (α := α) β) := by
  intro A B h
  have hh := congrArg (split α β d L) h
  rw [split_first,split_first] at hh
  exact siteHom_injective hh

end Probe
end Kpz.Yangian.Cells
