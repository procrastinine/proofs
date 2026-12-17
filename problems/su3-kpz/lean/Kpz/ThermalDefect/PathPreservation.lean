import Kpz.ThermalState.FusionSlotSymmetry
import Kpz.ThermalDefect.Placement

/-!
# Restriction to the physical Young path

The only input about the physical copy in the tensor power is its
description as a simultaneous eigenspace. The auxiliary action uses
only the matrix-unit brackets.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalState.Fusion Kpz.Profile Kpz.Profile.Scatter
open scoped Kronecker ComplexConjugate Topology

namespace Kpz.ThermalDefect.Slots

variable {d k a s b m n : ℕ}
  {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ] {P : Placement k d b m}

/-- The physical copy is exactly the joint eigenspace with the given contents. -/
def Placement.IsPath (P : Placement k d b m) : Prop :=
  ∀ ψ, (P.j * P.p) *ᵥ ψ = ψ ↔
    ∀ j, murphy j ψ = pathContents b m j • ψ

lemma path_fibres (v : ι × Cfg k (b*m) → ℂ) :
    PathSpace (slotPerm ι k (b*m)) (pathContents b m) v ↔
      ∀ a j, murphy j (fun x => v (a,x)) = pathContents b m j • (fun x => v (a,x)) := by
  have ha (a : ι) (p : Fin (b*m)) (x : Cfg k (b*m)) :
      (jucys (slotPerm ι k (b*m)) p *ᵥ v) (a,x) = murphy p (fun w => v (a,w)) x := by
    simp only [jucys,Matrix.sum_mulVec,Finset.sum_apply,slotPerm_apply,murphy,swapAction,
      Equiv.swap_comm p]
  constructor
  · intro h a j
    funext x
    rw [← ha,h j]
    rfl
  · intro h j
    funext ⟨a,x⟩
    rw [ha,h]
    rfl

omit [Fintype κ] [DecidableEq κ] [DecidableEq μ] in
lemma physical_fibre (A : Matrix κ μ ℂ) (v : ι × μ → ℂ) (i : ι) (w : κ) :
    (((1:Mat ι) ⊗ₖ A) *ᵥ v) (i,w) = (A *ᵥ (fun x => v (i,x))) w := by
  simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    Matrix.one_apply,ite_mul]

theorem Placement.IsPath.project (h : P.IsPath) (v : ι × Cfg k (b*m) → ℂ) :
    (((1:Mat ι) ⊗ₖ (P.j * P.p)) *ᵥ v = v) ↔
      PathSpace (slotPerm ι k (b*m)) (pathContents b m) v := by
  rw [path_fibres]
  constructor
  · intro he i
    apply (h _).mp
    funext w
    rw [← physical_fibre,he]
  · intro he
    funext ⟨i,w⟩
    rw [physical_fibre,(h _).mpr (he i)]

theorem Placement.IsPath.restricts (h : P.IsPath) (R : RectangleModule ι k a s) (z : ℂ) :
    let M := orderedSlots (slotGate (b:=b) (m:=m) R z)
    Restricts P.j M (physicalBlock P.p P.j M) := by
  intro M
  let J := (1:Mat ι) ⊗ₖ P.j
  let E := (1:Mat ι) ⊗ₖ (P.j * P.p)
  have he : E * J = J := by
    unfold J E
    rw [← mul_kronecker_mul,Matrix.mul_assoc,P.left,Matrix.mul_one,Matrix.mul_one]
  have hfix : E * (M * J) = M * J := by
    apply Matrix.ext_of_mulVec_single
    intro j
    rw [← mulVec_mulVec,← mulVec_mulVec]
    apply (h.project _).mpr
    apply slot_preservation
    exact (h.project _).mp (by rw [mulVec_mulVec,he])
  unfold Restricts physicalBlock
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← mul_kronecker_mul,
    Matrix.one_mul,Matrix.mul_assoc]
  exact hfix.symm

end Kpz.ThermalDefect.Slots
