import Kpz.LaxFamily.Reality
import Kpz.ThermalState.Embedding
import Kpz.Setting.GaugeDynamics

/-!
# Conjugation in the physical basis

The reality assumption on a Lax family supplies a common conjugation on the
physical spins. We need it on Gibbs densities as well as on observables.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting
open Kpz.ThermalState Kpz.Yangian Kpz.Experiment Kpz.Singlet

section Mat

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Conjugation by the antiunitary with matrix part `u`. -/
def twist (u : Matrix ι ι ℂ) : Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ where
  toFun X := u * cj X * uᴴ
  map_add' X Y := by rw [cj_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by
    simp only [RingHom.id_apply, ← Complex.coe_smul, cj_smul, Complex.star_def,
      Complex.conj_ofReal, Matrix.mul_smul, Matrix.smul_mul]

theorem twist_apply (u X : Matrix ι ι ℂ) : twist u X = u * cj X * uᴴ := rfl

variable {u : Matrix ι ι ℂ} {v : Matrix κ κ ℂ}

theorem unitary_prod (hu : u * uᴴ = 1) (hv : v * vᴴ = 1) :
    (u ⊗ₖ v) * (u ⊗ₖ v)ᴴ = 1 := by
  rw [conjTranspose_kron, ← mul_kronecker_mul, hu, hv, one_kronecker_one]

theorem twist_kron (X : Matrix ι ι ℂ) (Y : Matrix κ κ ℂ) :
    twist (u ⊗ₖ v) (X ⊗ₖ Y) = twist u X ⊗ₖ twist v Y := by
  rw [twist_apply, twist_apply, twist_apply, cj_kron, conjTranspose_kron,
    ← mul_kronecker_mul, ← mul_kronecker_mul]

theorem twist_smul (c : ℂ) (X : Matrix ι ι ℂ) : twist u (c • X) = star c • twist u X := by
  rw [twist_apply, twist_apply, cj_smul, Matrix.mul_smul, Matrix.smul_mul]

theorem twist_star (X : Matrix ι ι ℂ) : twist u Xᴴ = (twist u X)ᴴ := by
  rw [twist_apply, twist_apply, cj_conjTranspose, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem twist_one (hu : u * uᴴ = 1) : twist u 1 = 1 := by
  rw [twist_apply, cj_one, Matrix.mul_one, hu]

theorem twist_mul (hu : u * uᴴ = 1) (X Y : Matrix ι ι ℂ) :
    twist u (X * Y) = twist u X * twist u Y := by
  simp only [twist_apply, cj_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc uᴴ u, mul_eq_one_comm.mp hu, Matrix.one_mul]

/-- In particular, this conjugation preserves the real functional calculus. -/
def twistHom (hu : u * uᴴ = 1) : Matrix ι ι ℂ →ₐ[ℝ] Matrix ι ι ℂ :=
  AlgHom.ofLinearMap (twist u) (twist_one hu) (twist_mul hu)

theorem twist_weight (hu : u * uᴴ = 1) (H : Matrix ι ι ℂ) (β : ℝ) :
    twist u (weight H β) = weight (twist u H) β := by
  have hc : Continuous (twistHom hu) := (twist u).continuous_of_finiteDimensional
  have he := NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) (twistHom hu) hc
    (β • -H) ((NormedSpace.expSeries_radius_eq_top ℝ (Matrix ι ι ℂ)).symm ▸ edist_lt_top _ _)
  rw [map_smul, map_neg] at he
  exact he

end Mat

variable {d n : ℕ} {θ : Matrix (Fin d) (Fin d) ℂ}

theorem twist_loc [NeZero d] (hu : θ * θᴴ = 1) (j : Fin n) (A : Matrix (Fin d) (Fin d) ℂ) :
    twist (tp θ) (loc j A) = loc j (twist θ A) := by
  rw [twist_apply, cj_loc, tp_conjTranspose, conj_tp_loc hu, twist_apply]

theorem twist_pad_two [NeZero d] (hu : θ * θᴴ = 1) {o : ℕ} (h : o+2 ≤ n)
    (M : Obs d 2) : twist (tp θ) (padL d 0 n o 2 M) = padL d 0 n o 2 (twist (tp θ) M) := by
  have hc : cj (padL d 0 n o 2 M) = padL d 0 n o 2 (cj M) := by
    rw [complete_two M]
    simp only [map_sum, map_smul, cj_sum, cj_smul, tp2, cj_mul, cj_loc, padL_mul h]
    refine sum_congr rfl fun x _ => ?_
    let i : Fin n := ⟨o, by omega⟩
    let j : Fin n := ⟨o+1, by omega⟩
    simp only [padL_loc h 0 0 i (by simp [i]), padL_loc h 0 1 j (by simp [j]), cj_loc]
  rw [twist_apply, twist_apply, hc, tp_conjTranspose, tp_conjTranspose, conj_tp_padL hu h]

end Kpz.ThermalRegister
