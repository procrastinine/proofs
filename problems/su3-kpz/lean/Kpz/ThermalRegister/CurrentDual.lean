import Kpz.ThermalRegister.CurrentCovariance
import Kpz.ThermalState.Marginal

/-!
# Dual two-site observables for current coefficients

Vanishing of a microscopic current would make the interaction scalar.
This gives independence over the reals. Hermiticity then gives complex
independence, so all coefficients can be read out on two sites.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.Yangian Kpz.Experiment Kpz.Singlet

variable {d N : ℕ} [NeZero d] {S : Setting N d} {η : Bond d}

/-- Complex-linear extension of the microscopic current. -/
def spinCurrent (η : Bond d) (S : Setting N d) :
    (Fin N → ℂ) →ₗ[ℂ] Obs d 2 :=
  Complex.I • (adM η.h ∘ₗ locL 1 ∘ₗ S.V.lc)

theorem spinCurrent_apply (η : Bond d) (S : Setting N d) (x : Fin N → ℂ) :
    spinCurrent η S x = η.jcur2 (S.V.lc x) := rfl

theorem spinCurrent_star (η : Bond d) (S : Setting N d) (x : Fin N → ℂ) :
    spinCurrent η S (star x) = (spinCurrent η S x)ᴴ := by
  rw [spinCurrent_apply, spinCurrent_apply, ← S.V.lc_conjTranspose]
  rw [Bond.jcur2, Bond.jcur2, conjTranspose_smul, conjTranspose_sub, conjTranspose_mul,
    conjTranspose_mul, conjTranspose_loc, η.herm, Complex.star_def, Complex.conj_I,
    neg_smul, ← smul_neg, neg_sub]

theorem spinCurrent_real_kernel (he : η.h = toCfg S.h) {y : Fin N → ℝ}
    (h : spinCurrent η S (fun j => (y j : ℂ)) = 0) : y = 0 := by
  by_contra hy
  have hp : 0 < (ntr (curOf S y * curOf S y)).re := (lfCurrent N d S y hy).2.2.2.2.2
  have hc : toCfg (curOf S y) = 0 := by
    rw [← jcur2_bondOf]
    rw [spinCurrent_apply, ← S.V.act_eq_lc, Bond.jcur2, he] at h
    exact h
  simp only [ntr, ← trace_toCfg (curOf S y * _), toCfg_mul, hc, trace_zero,
    mul_zero, Complex.zero_re, lt_self_iff_false] at hp

theorem spinCurrent_injective (he : η.h = toCfg S.h) :
    LinearMap.ker (spinCurrent η S) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro x hx
  have hpart (z : Fin N → ℂ) (hz : spinCurrent η S z = 0) (j : Fin N) :
      (z j).re = 0 := by
    have hsum : spinCurrent η S (z + star z) = 0 := by
      rw [map_add, spinCurrent_star, hz, conjTranspose_zero, add_zero]
    have heq : z + star z = fun i => ((2 * (z i).re : ℝ) : ℂ) := by
      funext i
      simp [Complex.add_conj]
    rw [heq] at hsum
    have h₀ : 2 * (z j).re = 0 := congrFun (spinCurrent_real_kernel he hsum) j
    linarith
  funext j
  apply Complex.ext
  · exact hpart x hx j
  · have hi := hpart (Complex.I • x) (by rw [map_smul, hx, smul_zero]) j
    simpa [Complex.mul_re] using hi

theorem current_dual (he : η.h = toCfg S.h) :
    ∃ T : Fin N → Obs d 2, ∀ a b, ntr (T a * η.jcur2 (S.V.T b)) =
      if a = b then 1 else 0 := by
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective _ (spinCurrent_injective he)
  refine ⟨fun a => dualMatrix ((LinearMap.proj a) ∘ₗ g), fun a b => ?_⟩
  rw [ntr_mul_comm, dualMatrix_eval, LinearMap.comp_apply, LinearMap.proj_apply,
    ← S.V.act_single b, S.V.act_eq_lc, ← spinCurrent_apply, ← LinearMap.comp_apply, hg]
  by_cases hab : a = b <;> simp [Pi.single_apply, hab]

end Kpz.ThermalRegister
