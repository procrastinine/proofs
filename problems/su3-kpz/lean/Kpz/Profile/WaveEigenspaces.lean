import Kpz.Profile.WaveGap

/-!
# Orthogonal resolution of the auxiliary Casimir

Only the eigenspaces of the self-adjoint Casimir are needed for the
logarithmic potential. Distinct irreducible representations may have
the same eigenvalue, and no decomposition of an eigenspace into such
representations will be used.
-/
noncomputable section
open Matrix Module.End
open scoped InnerProductSpace
namespace Kpz.Profile.Casimir

open Kpz.CurrentBound Kpz.LaxFamily Kpz.Lax
variable {α : Type} [Fintype α] [DecidableEq α]
variable {N d : ℕ} {S : Kpz.LaxFamily.Setting N d}
variable (A : Rep S.𝔤 α)

def hilbert : Module.End ℂ (EuclideanSpace ℂ (α × α)) := hsEquiv.conj A.casL

lemma hilbert_apply (X : Matrix α α ℂ) : hilbert A (hsEquiv X) = hsEquiv (A.cas X) := by
  change hsEquiv (A.casL (hsEquiv.symm (hsEquiv X))) = _
  rw [LinearEquiv.symm_apply_apply,Rep.casL_apply]

lemma symmetric : (hilbert A).IsSymmetric := by
  intro x y
  obtain ⟨X,rfl⟩ := hsEquiv.surjective x
  obtain ⟨Y,rfl⟩ := hsEquiv.surjective y
  rw [hilbert_apply,hilbert_apply,inner_hsEquiv,inner_hsEquiv,A.trace_cas_symm]

abbrev Mode := Eigenvalues (hilbert A)

def value (j : Mode A) : ℝ := (j.val:ℂ).re

lemma value_eq (j : Mode A) : (value A j:ℂ) = j.val :=
  Complex.conj_eq_iff_re.mp ((symmetric A).conj_eigenvalue_eq_self j.property)

lemma value_injective : Function.Injective (value A) := by
  intro i j h
  apply Subtype.ext
  exact (value_eq A i).symm.trans ((congrArg Complex.ofReal h).trans (value_eq A j))

/-- Orthogonal projection onto the mode with a given Casimir. -/
def component (j : Mode A) : Module.End ℂ (Matrix α α ℂ) where
  toFun X := hsEquiv.symm (((symmetric A).diagonalization (hsEquiv X) j).val)
  map_add' X Y := by simp
  map_smul' c X := by simp

lemma component_sum (Y : Matrix α α ℂ) : ∑ j, component A j Y = Y := by
  have h := (symmetric A).diagonalization_symm_apply ((symmetric A).diagonalization (hsEquiv Y))
  rw [LinearIsometryEquiv.symm_apply_apply] at h
  change ∑ j, hsEquiv.symm (((symmetric A).diagonalization (hsEquiv Y) j).val) = Y
  rw [← map_sum,← h,LinearEquiv.symm_apply_apply]

lemma component_eigen (j : Mode A) (Y : Matrix α α ℂ) :
    A.cas (component A j Y) = (value A j:ℂ) • component A j Y := by
  have h := mem_eigenspace_iff.mp (((symmetric A).diagonalization (hsEquiv Y) j).property)
  apply hsEquiv.injective
  rw [← hilbert_apply,map_smul,value_eq]
  have he : hsEquiv (component A j Y) = ((symmetric A).diagonalization (hsEquiv Y) j).val :=
    LinearEquiv.apply_symm_apply _ _
  rw [he]
  exact h

lemma component_casimir (j : Mode A) (Y : Matrix α α ℂ) :
    component A j (A.cas Y) = (value A j:ℂ) • component A j Y := by
  have h := (symmetric A).diagonalization_apply_self_apply (hsEquiv Y) j
  rw [hilbert_apply] at h
  change hsEquiv.symm (((symmetric A).diagonalization (hsEquiv (A.cas Y)) j).val) = _
  rw [h,value_eq]
  exact map_smul hsEquiv.symm _ _

lemma component_other {j : Mode A} {c : ℝ} {Y : Matrix α α ℂ}
    (hc : A.cas Y = (c:ℂ) • Y) (hj : c ≠ value A j) : component A j Y = 0 := by
  have h := component_casimir A j Y
  rw [hc,map_smul,← sub_eq_zero,← sub_smul] at h
  exact (smul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (by exact_mod_cast hj))

lemma component_fixed {j : Mode A} {Y : Matrix α α ℂ}
    (hc : A.cas Y = (value A j:ℂ) • Y) : component A j Y = Y := by
  have h := component_sum A Y
  rw [Finset.sum_eq_single j] at h
  · exact h
  · intro i _ hi
    exact component_other A hc (fun he => hi ((value_injective A he).symm))
  · simp

lemma component_equivariant (j : Mode A) (b : Fin N) (Y : Matrix α α ℂ) :
    component A j (adM (A.T b) Y) = adM (A.T b) (component A j Y) := by
  have he (i : Mode A) : A.cas (adM (A.T b) (component A i Y)) =
      (value A i:ℂ) • adM (A.T b) (component A i Y) := by
    rw [casimir_ad,component_eigen,map_smul]
  conv_lhs => rw [← component_sum A Y,map_sum,map_sum]
  rw [Finset.sum_eq_single j]
  · exact component_fixed A (he j)
  · intro i _ hi
    exact component_other A (he i) (fun e => hi (value_injective A e))
  · simp

lemma mode_unit_vector (j : Mode A) :
    ∃ Y : Matrix α α ℂ, A.cas Y = (value A j:ℂ) • Y ∧ hn Y = 1 := by
  have h : HasEigenvalue (hilbert A) j.val := j.property
  obtain ⟨x,hx,hx'⟩ := h.exists_hasEigenvector
  obtain ⟨X,rfl⟩ := hsEquiv.surjective x
  have hX := mem_eigenspace_iff.mp hx
  rw [hilbert_apply,← map_smul,← value_eq] at hX
  have he := hsEquiv.injective hX
  have h₀ : 0 < hn X := norm_pos_iff.mpr hx'
  refine ⟨(↑(hn X):ℂ)⁻¹ • X,?_,?_⟩
  · rw [Rep.cas_smul,he,smul_comm]
  · rw [hn_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h₀,inv_mul_cancel₀ h₀.ne']

lemma value_nonneg (j : Mode A) : 0 ≤ value A j := by
  obtain ⟨Y,hc,hy⟩ := mode_unit_vector A j
  have h := energy A hc
  rw [hy,one_pow,mul_one] at h
  rw [← h]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

end Kpz.Profile.Casimir
