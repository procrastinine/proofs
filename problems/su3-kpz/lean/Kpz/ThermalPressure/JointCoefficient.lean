import Kpz.ThermalPressure.JointCyclic

/-!
# Spectral projection of general equilibrium vectors
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut
open scoped Topology BigOperators

open Metric Set
open scoped ComplexConjugate

namespace Kpz.ThermalPressure

open scoped InnerProductSpace
open ThermalTransport

namespace Joint

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι : Type*} {R : ι → H →L[ℂ] H} {E : Equilibrium H}
  {ρ : C(X,ℂ) →⋆ₐ[ℂ] (H →L[ℂ] H)} {e : H}

variable [MeasurableSpace X] [BorelSpace X]

section
variable (ρ e)

def project : H →L[ℂ] cyclicSpace ρ e := by
  let : CompleteSpace (cyclicSpace ρ e) := (cyclicSpace_closed ρ e).completeSpace_coe
  exact (cyclicSpace ρ e).orthogonalProjectionOnto

omit [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] in
lemma inner_project (x : H) (y : cyclicSpace ρ e) :
    ⟪project ρ e x,y⟫_ℂ = ⟪x,y.val⟫_ℂ := by
  let : CompleteSpace (cyclicSpace ρ e) := (cyclicSpace_closed ρ e).completeSpace_coe
  exact Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right y x

end

variable (D : Transform ρ e)

def coeff : H →L[ℂ] Lp ℂ 2 (cyclicLaw ρ e) :=
  D.transform.toContinuousLinearMap.comp (project ρ e)

lemma coeff_mem {x : H} (hx : x ∈ cyclicSpace ρ e) :
    coeff D x = D.transform ⟨x,hx⟩ := by
  let : CompleteSpace (cyclicSpace ρ e) := (cyclicSpace_closed ρ e).completeSpace_coe
  change D.transform (project ρ e x) = _
  exact congrArg D.transform
    ((cyclicSpace ρ e).orthogonalProjectionOnto_mem_subspace_eq_self ⟨x,hx⟩)

lemma inner_coeff (x : H) {y : H} (hy : y ∈ cyclicSpace ρ e) :
    ⟪coeff D x, coeff D y⟫_ℂ = ⟪x,y⟫_ℂ := by
  rw [coeff_mem D hy]
  change ⟪D.transform (project ρ e x), D.transform _⟫_ℂ = _
  rw [LinearIsometry.inner_map_map, inner_project]

lemma coeff_mul (x : H) (f : C(X,ℂ)) :
    ∀ᵐ y ∂cyclicLaw ρ e, coeff D (ρ f x) y = f y * coeff D x y := by
  have h : project ρ e (ρ f x) =
      ⟨ρ f (project ρ e x).val,cyclicSpace_invariant _ _ _ _ (project ρ e x).2⟩ := by
    refine ext_inner_right ℂ fun v => ?_
    rw [inner_project]
    change ⟪ρ f x,v.val⟫_ℂ = ⟪ρ f (project ρ e x).val,v.val⟫_ℂ
    rw [← ContinuousLinearMap.adjoint_inner_right,← ContinuousLinearMap.adjoint_inner_right,
      ← ContinuousLinearMap.star_eq_adjoint,← map_star]
    exact (inner_project ρ e x ⟨_,cyclicSpace_invariant _ _ _ _ v.2⟩).symm
  change ∀ᵐ y ∂cyclicLaw ρ e, D.transform (project ρ e (ρ f x)) y = _
  rw [h]
  exact D.action (f := f) f.continuous.measurable .rfl (project ρ e x)

lemma coeff_eval (f : C(X,ℂ)) :
    ∀ᵐ y ∂cyclicLaw ρ e, coeff D (ρ f e) y = f y := by
  rw [coeff_mem D (cyclicSpace_invariant _ _ _ _ (cyclicSpace_generator _ _))]
  exact D.formula f

end Joint

end Kpz.ThermalPressure
