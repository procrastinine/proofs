module

public import Quench.Potts.RowLine

/-!
# Recovering the Hamiltonian of a single eigenline

A derivative along real weights determines the energy. This uses the
microscopic row derivative and requires no regularity assumption on a
chosen family of eigenvalues or vectors.
-/

@[expose] public section
noncomputable section

open Finset Matrix
namespace Quench.Potts.RowLine

variable {J C : Type*} [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C]
  {s : Equiv.Perm J} (L : RowLine C s)

theorem T_eigen (r : ℝ) :
    ((T s r).map Complex.ofReal) *ᵥ L.v = L.value ((T s r).map Complex.ofReal) • L.v := by
  rw [← transfer_ofReal]
  exact L.transfer_eigen _

theorem T_mulVec_deriv (b : J → C) :
    HasDerivAt (fun r => ((T s r).map Complex.ofReal *ᵥ L.v) b)
      (((G s).map Complex.ofReal *ᵥ L.v) b) 0 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
  exact HasDerivAt.fun_sum fun i _ => (T_deriv s b i).ofReal_comp.mul_const _

theorem T_value_deriv :
    HasDerivAt (fun r => L.value ((T s r).map Complex.ofReal))
      (L.value ((G s).map Complex.ofReal)) 0 :=
  (L.T_mulVec_deriv L.pivot).div_const _

theorem G_eigen :
    (G s).map Complex.ofReal *ᵥ L.v =
      L.value ((G s).map Complex.ofReal) • L.v := by
  funext b
  have hd := L.T_mulVec_deriv b
  simp only [L.T_eigen, Pi.smul_apply, smul_eq_mul] at hd
  exact hd.unique (L.T_value_deriv.mul_const _)

theorem G_eq :
    (G (C := C) s).map Complex.ofReal =
      (2 * Fintype.card J : ℂ) • 1 - (H s).map Complex.ofReal := by
  ext b a
  simp [G, Matrix.one_apply, apply_ite Complex.ofReal]

theorem H_eigen :
    (H s).map Complex.ofReal *ᵥ L.v =
      L.value ((H s).map Complex.ofReal) • L.v := by
  have h := L.G_eigen
  rw [G_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    L.value_sub, L.value_smul, L.value_one, mul_one, sub_smul] at h
  exact sub_right_inj.mp h

theorem energy_deriv :
    HasDerivAt (fun r : ℝ => L.value (transfer C s (r : ℂ)))
      ((2 * Fintype.card J : ℂ) - L.value ((H s).map Complex.ofReal)) 0 := by
  simpa only [transfer_ofReal, G_eq, L.value_sub, L.value_smul, L.value_one,
    mul_one] using L.T_value_deriv

end Quench.Potts.RowLine
end
