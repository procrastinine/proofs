import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Kpz.Singlet.Evolve

/-!
# Every unitary matrix is an exponential

`exists_log_unitary`: a unitary matrix `U` is `exp(iH)` for a Hermitian `H` (continuous functional
calculus with the argument function; the spectrum of `U` lies on the unit circle and is finite).
`exists_expI_eq`: the same with `Kpz.Singlet.expI H 1 = e^{iH}`.
-/

noncomputable section

set_option linter.deprecated false

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Kpz.Rep

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **A unitary matrix is `exp(iH)` with `H` Hermitian.** -/
theorem exists_log_unitary (U : Matrix n n ℂ) (hU : U * Uᴴ = 1) :
    ∃ H : Matrix n n ℂ, Hᴴ = H ∧ NormedSpace.exp (Complex.I • H) = U := by
  have hUu : U ∈ unitary (Matrix n n ℂ) := by
    refine ⟨?_, ?_⟩
    · show star U * U = 1
      rw [star_eq_conjTranspose]; exact mul_eq_one_comm.mp hU
    · show U * star U = 1
      rw [star_eq_conjTranspose]; exact hU
  have hN : IsStarNormal U := ⟨by
    show Commute (star U) U
    rw [Commute, SemiconjBy, hUu.1, hUu.2]⟩
  have hfin : (spectrum ℂ U).Finite := Matrix.finite_spectrum U
  set f : ℂ → ℂ := fun z => ((Complex.arg z : ℝ) : ℂ) with hf
  set H := cfc f U with hH
  refine ⟨H, ?_, ?_⟩
  · rw [← star_eq_conjTranspose, hH, ← cfc_star]
    refine cfc_congr fun z _ => ?_
    simp [hf]
  · have h1 : Complex.I • H = cfc (fun z => Complex.I * f z) U := by
      rw [hH, cfc_const_mul _ _ _ (hfin.continuousOn _)]
    have h2 : NormedSpace.exp (Complex.I • H)
        = cfc (fun z => NormedSpace.exp (Complex.I * f z)) U := by
      rw [h1]
      have hN2 : IsStarNormal (cfc (fun z => Complex.I * f z) U) := cfc_predicate _ _
      rw [← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ) (p := IsStarNormal) hN2,
        ← cfc_comp' _ _ _ ((hfin.image _).continuousOn _) (hfin.continuousOn _)]
    rw [h2]
    conv_rhs => rw [← cfc_id' ℂ U]
    refine cfc_congr fun z hz => ?_
    have hz1 : ‖z‖ = 1 := by
      have := spectrum.subset_circle_of_unitary hUu hz
      simpa using this
    rw [← Complex.exp_eq_exp_ℂ, hf]
    have e := Complex.norm_mul_exp_arg_mul_I z
    rw [hz1, Complex.ofReal_one, one_mul] at e
    rw [mul_comm]; exact e

/-- **A unitary matrix is `e^{iH}` with `H` Hermitian**, with `Kpz.Singlet.expI`. -/
theorem exists_expI_eq (U : Matrix n n ℂ) (hU : U * Uᴴ = 1) :
    ∃ H : Matrix n n ℂ, Hᴴ = H ∧ Kpz.Singlet.expI H 1 = U := by
  obtain ⟨H, hH, he⟩ := exists_log_unitary U hU
  refine ⟨H, hH, ?_⟩
  unfold Kpz.Singlet.expI
  rw [one_smul]
  exact he

end Kpz.Rep
