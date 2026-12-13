import Kpz.Profile.ScatterPositiveSpan

/-!
# Scalar functional calculus on common eigenvectors

We apply the Hermitian functional calculus at arbitrary eigenvectors,
including vectors with an additional spectator index.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound
open scoped ComplexOrder MatrixOrder

namespace Kpz.Profile.Scatter

variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : Matrix ι ι ℂ}
  {v : ι → ℂ} {μ : ℝ}

lemma diagonal_action (a : ι → ℂ) (v : ι → ℂ) (i : ι) :
    (diagonal a *ᵥ v) i = a i * v i := by
  simp [Matrix.mulVec, dotProduct, diagonal_apply]

lemma eigen_coordinates (hV : V.IsHermitian) (hv : V *ᵥ v = (μ : ℂ) • v) (i : ι) :
    hV.eigenvalues i = μ ∨ (star hV.eigenvectorUnitary.val *ᵥ v) i = 0 := by
  let U := hV.eigenvectorUnitary
  have he : (star U.val) * V = diagonal (RCLike.ofReal ∘ hV.eigenvalues) * star U.val := by
    rw [← hV.conjStarAlgAut_star_eigenvectorUnitary, Unitary.conjStarAlgAut_apply,
      Unitary.coe_star, star_star]
    change star U.val * V = star U.val * V * U.val * star U.val
    rw [Matrix.mul_assoc, ← Unitary.coe_star, Unitary.coe_mul_star_self, Matrix.mul_one]
  have h := congrArg (fun X => X *ᵥ v) he
  simp only [← mulVec_mulVec, hv, mulVec_smul] at h
  have hi := congrFun h i
  rw [Pi.smul_apply, smul_eq_mul, diagonal_action] at hi
  have hh := mul_eq_zero.mp (show ((hV.eigenvalues i : ℂ) - μ) * (star U.val *ᵥ v) i = 0 by
    rw [sub_mul, hi]
    exact sub_self _)
  exact hh.imp_left fun h => Complex.ofReal_injective (sub_eq_zero.mp h)

lemma eigen_index (hV : V.IsHermitian) (hv₀ : v ≠ 0) (hv : V *ᵥ v = (μ : ℂ) • v) :
    ∃ i, hV.eigenvalues i = μ := by
  by_contra! h
  have he : star hV.eigenvectorUnitary.val *ᵥ v = 0 :=
    funext fun i => (eigen_coordinates hV hv i).resolve_left (h i)
  have he' := congrArg (fun w => hV.eigenvectorUnitary.val *ᵥ w) he
  rw [mulVec_mulVec, ← Unitary.coe_star, Unitary.coe_mul_star_self, one_mulVec, mulVec_zero] at he'
  exact hv₀ he'

lemma cfc_on_vector (hV : V.IsHermitian) (f : ℝ → ℝ) (hv : V *ᵥ v = (μ : ℂ) • v) :
    cfc f V *ᵥ v = (f μ : ℂ) • v := by
  let U := hV.eigenvectorUnitary
  have hd : diagonal (RCLike.ofReal ∘ f ∘ hV.eigenvalues) *ᵥ (star U.val *ᵥ v) =
      (f μ : ℂ) • (star U.val *ᵥ v) := by
    funext i
    rw [diagonal_action, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Function.comp_apply]
    rcases eigen_coordinates hV hv i with hi | hi
    · rw [hi]
      rfl
    change (star U.val *ᵥ v) i = 0 at hi
    rw [hi, mul_zero, mul_zero]
  rw [hV.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, ← mulVec_mulVec,
    ← mulVec_mulVec, hd, mulVec_smul, mulVec_mulVec, ← Unitary.coe_star,
    Unitary.coe_mul_star_self, one_mulVec]

lemma positive_eigenvalue (hV : V.PosDef) (hv₀ : v ≠ 0) (hv : V *ᵥ v = (μ : ℂ) • v) :
    0 < μ := by
  obtain ⟨i, rfl⟩ := eigen_index hV.1 hv₀ hv
  exact hV.eigenvalues_pos i

lemma sqrt_on_vector (hV : V.PosDef) (hv : V *ᵥ v = (μ : ℂ) • v) :
    CFC.sqrt V *ᵥ v = (Real.sqrt μ : ℂ) • v := by
  rw [CFC.sqrt_eq_real_sqrt V (Matrix.nonneg_iff_posSemidef.mpr hV.posSemidef),
    cfcₙ_eq_cfc (f := Real.sqrt)]
  exact cfc_on_vector hV.1 _ hv

lemma sqrt_unit (hV : V.PosDef) : IsUnit (CFC.sqrt V) := by
  apply isUnit_of_mul_isUnit_left (y := CFC.sqrt V)
  rw [CFC.sqrt_mul_sqrt_self V (Matrix.nonneg_iff_posSemidef.mpr hV.posSemidef)]
  exact hV.isUnit

lemma sqrt_lift (hV : V.PosDef) (d : ℕ) :
    CFC.sqrt (auxHom ι (Fin d) V) = auxHom ι (Fin d) (CFC.sqrt V) := by
  have hA : (auxHom ι (Fin d) V).PosDef := hV.kronecker Matrix.PosDef.one
  apply Matrix.ext_of_mulVec_single
  intro i
  refine hermitian_test (W := LinearMap.eqLocus (CFC.sqrt (auxHom ι (Fin d) V)).mulVecLin
    (auxHom ι (Fin d) (CFC.sqrt V)).mulVecLin) hA.1 ?_ (Pi.single i 1)
  intro w _ z hw
  change CFC.sqrt (auxHom ι (Fin d) V) *ᵥ w = auxHom ι (Fin d) (CFC.sqrt V) *ᵥ w
  rw [sqrt_on_vector hA hw]
  funext ⟨a, j⟩
  have he := congrArg (siteComponent j) hw
  rw [component_aux, map_smul] at he
  have hs := sqrt_on_vector hV he
  rw [← component_aux, ← map_smul] at hs
  exact congrFun hs.symm a

end Kpz.Profile.Scatter
