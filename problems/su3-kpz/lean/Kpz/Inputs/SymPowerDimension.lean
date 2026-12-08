import Kpz.Inputs.PieriShapes
import TauCeti.Data.Sym.Basic
import TauCeti.RepresentationTheory.ClassicalGroups.ExtremeShape
import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Differential
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
attribute [local instance 100] LieRing.ofAssociativeRing
open TauCeti Module
open scoped TensorProduct

namespace Kpz.Inputs

/-- Symmetric word coefficients are arbitrary functions on unordered words. -/
def symOrbitEquiv {d t : ℕ} (S : Submodule ℂ (EuclideanSpace ℂ (Fin t → Fin d)))
    (hS : ∀ v : EuclideanSpace ℂ (Fin t → Fin d), v ∈ S ↔
      ∀ (σ : Equiv.Perm (Fin t)) (w : Fin t → Fin d), v (w ∘ σ) = v w) :
    S ≃ₗ[ℂ] (Sym (Fin d) t → ℂ) where
  toFun v z := v.1 ((Sym.ofFn_surjective z).choose)
  invFun f := ⟨WithLp.toLp 2 (fun w => f (Sym.ofFn w)),
    (hS _).mpr (fun σ w => congrArg f (Sym.ofFn_comp_perm σ w))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by
    apply Subtype.ext
    apply PiLp.ext
    intro w
    have h := (Sym.ofFn_surjective (Sym.ofFn w)).choose_spec
    obtain ⟨σ, hw⟩ := Sym.ofFn_eq_ofFn_iff.mp h
    change v.1 ((Sym.ofFn_surjective (Sym.ofFn w)).choose) = v.1 w
    exact (((hS _).mp v.2 σ _).symm).trans (congrArg _ hw)
  right_inv f := by
    funext z
    exact congrArg f (Sym.ofFn_surjective z).choose_spec

/-- The one-row irreducible of length `t` has one basis vector per unordered word. -/
theorem finrank_glIrreducible_row {d t : ℕ} (hd : 1 ≤ d) :
    finrank ℂ (glIrreducible d fun i => ((rowShape t).rowLen i : ℂ)) =
      Fintype.card (Sym (Fin d) t) := by
  let μ := rowShape t
  have h₁ : μ.colLen 0 ≤ 1 := by simp [μ, rowShape]; split <;> omega
  let : AddCommGroup (weylModuleOfShape ℂ d μ).toSubmodule := inferInstance
  let := LieRingModule.compLieHom (weylModuleOfShape ℂ d μ).toSubmodule
    (isPolynomialRep_weylRepOfShape d μ).isRationalRep.differential
  let e := (nonempty_lieModuleEquiv_weylRepOfShape_glIrreducible
    (n := d) (μ := μ) (h₁.trans hd)).some
  let f := weylRepOfShapeEquivSymPowerRep ℂ d μ h₁
  calc
    _ = finrank ℂ (weylModuleOfShape ℂ d μ).toSubmodule := e.toLinearEquiv.finrank_eq.symm
    _ = _ := f.toLinearEquiv.finrank_eq.trans (by
      rw [finrank_eq_card_basis ((Pi.basisFun ℂ (Fin d)).symmetricPower μ.card)]
      simp [μ, rowShape])

end Kpz.Inputs
