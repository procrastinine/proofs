import Kpz.ThermalRegister.BlockReality
import Kpz.ThermalCurrent.Contraction

/-!
# Conjugation of a row and a weighted partial trace

The auxiliary and physical conjugations commute with the partial
expectation. At zero rapidity the local minus signs appear twice in a
conjugation by the row, so the resulting map preserves reality.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.Yangian Kpz.Experiment Kpz.Singlet

open Kpz.ThermalCurrent

variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
  {V : Matrix α α ℂ} {U : Matrix ι ι ℂ}

theorem twist_trR (hu : U * Uᴴ = 1) (M : Matrix (α × ι) (α × ι) ℂ) :
    twist V (trR M) = trR (twist (V ⊗ₖ U) M) := by
  have hc : cj (trR M) = trR (cj M) := by
    ext a b
    simp [cj_apply, trR_apply, star_sum]
  have he : V ⊗ₖ U = (1 ⊗ₖ U) * (V ⊗ₖ (1 : Matrix ι ι ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [twist_apply, hc, twist_apply, he, conjTranspose_mul, conjTranspose_kron,
    conjTranspose_kron, conjTranspose_one, conjTranspose_one,
    Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, trR_one_kron_comm]
  simp only [Matrix.mul_assoc, ← mul_kronecker_mul, mul_eq_one_comm.mp hu,
    Matrix.one_mul, Matrix.mul_one, trR_kron_mul, trR_mul_kron]

theorem twist_contract (hv : V * Vᴴ = 1) (hu : U * Uᴴ = 1)
    (P : Matrix ι ι ℂ) (M : Matrix (α × ι) (α × ι) ℂ) :
    twist V (contract P M) = contract (twist U P) (twist (V ⊗ₖ U) M) := by
  rw [contract_eq, contract_eq, twist_trR hu, twist_mul (unitary_prod hv hu),
    siteHom_apply, twist_kron, twist_one hv, siteHom_apply]

variable {d n N : ℕ} [NeZero d] {θ : One d} {R : Gate α d}

theorem twist_Ug (hv : V * Vᴴ = 1) (hu : θ * θᴴ = 1)
    (hr : twist (V ⊗ₖ θ) R.R = -R.R) :
    twist (V ⊗ₖ (tp θ : Obs d n)) R.Ug = ((-1:ℂ)^(lI n).length) • R.Ug := by
  change twist (V ⊗ₖ (tp θ : Obs d n)) (UgOf R.R) = ((-1:ℂ)^(lI n).length) • UgOf R.R
  rw [twist_apply, UgOf_cj, Ug_conj hv hu, ← twist_apply, hr]
  exact UgOf_neg_list _ _

theorem twist_sweep (hv : V * Vᴴ = 1) (hu : θ * θᴴ = 1)
    (hr : twist (V ⊗ₖ θ) R.R = -R.R) (X : Matrix (α × Cfg d n) (α × Cfg d n) ℂ) :
    twist (V ⊗ₖ tp θ) (R.Ugᴴ * X * R.Ug) = R.Ugᴴ * twist (V ⊗ₖ tp θ) X * R.Ug := by
  have h : star ((-1:ℂ)^(lI n).length) * ((-1:ℂ)^(lI n).length) = 1 := by
    rw [star_pow, star_neg, star_one, ← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [twist_mul (unitary_prod hv (tp_unitary hu)), twist_mul (unitary_prod hv (tp_unitary hu)),
    twist_star, twist_Ug hv hu hr, conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, h, one_smul]

variable {S : Setting N d} {κ : ℕ → Type} [∀ s, Fintype (κ s)] [∀ s, DecidableEq (κ s)]
  {F : LaxData S κ} {y : Fin N → ℝ}

theorem contract_Z (F : LaxData S κ) (s : ℕ) (y : Fin N → ℝ) :
    contract (S.V.act y) (F.Z s) = (F.κX:ℂ) • (S.V.cT:ℂ) • (F.aux s).act y := by
  have h1 : contract (S.V.act y) (1 : Matrix (κ s × Fin d) (κ s × Fin d) ℂ) = 0 := by
    rw [← map_one (auxHom (κ s) (Fin d)), contract_aux, S.V.ntr_act, zero_smul]
  rw [LaxData.Z, map_add, map_smul, map_smul, h1, smul_zero, add_zero, LaxData.X,
    map_sum, Finset.smul_sum]
  conv_rhs => rw [Rep.act, Finset.smul_sum, Finset.smul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [contract_eq, siteHom_apply, trR_kron_mul_kron, Matrix.one_mul, ntr_mul_comm,
    S.V.ntr_T_mul_act, mul_smul, smul_comm (y b : ℂ)]

theorem twist_aux {s : ℕ} {V : Matrix (κ s) (κ s) ℂ} (hk : F.κX ≠ 0)
    (hv : V * Vᴴ = 1) (hu : θ * θᴴ = 1)
    (hz : twist (V ⊗ₖ θ) (F.Z s) = F.Z s) (hq : twist θ (S.V.act y) = S.V.act y) :
    twist V ((F.aux s).act y) = (F.aux s).act y := by
  have h := twist_contract hv hu (S.V.act y) (F.Z s)
  rw [hq, hz, contract_Z, twist_smul, twist_smul, Complex.star_def,
    Complex.conj_ofReal, Complex.conj_ofReal] at h
  exact smul_right_injective _ (Complex.ofReal_ne_zero.mpr S.cV_pos.ne')
    (smul_right_injective _ (Complex.ofReal_ne_zero.mpr hk) h)

end Kpz.ThermalRegister
