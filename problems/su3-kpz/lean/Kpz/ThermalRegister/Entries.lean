import Kpz.ThermalRegister.Scattering
import Kpz.LaxFamily.Create

/-!
# Coefficients of the mixed Casimir

Matrix entries on the physical site give operators on the register.
In this convention, taking a Hilbert--Schmidt adjoint exchanges
the two physical indices.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker

namespace Kpz.ThermalRegister

open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)


/-- The unnormalized trace inner product on the register. -/
def pairing (X Y : Matrix α α ℂ) := trace (Xᴴ * Y)

variable (X Y : Matrix α α ℂ)

theorem pairing_smul (z : ℂ) : pairing (z • X) Y = star z * pairing X Y := by
  rw [pairing, pairing, conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

theorem pairing_smul' (z : ℂ) : pairing X (z • Y) = z * pairing X Y := by
  rw [pairing, pairing, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

theorem pairing_sum {β : Type*} (s : Finset β) (B : β → Matrix α α ℂ) :
    pairing (∑ j ∈ s, B j) X = ∑ j ∈ s, pairing (B j) X := by
  simp only [pairing, conjTranspose_sum, sum_mul, Matrix.trace_sum]

theorem pairing_sum' {β : Type*} (s : Finset β) (B : β → Matrix α α ℂ) :
    pairing X (∑ j ∈ s, B j) = ∑ j ∈ s, pairing X (B j) := by
  simp only [pairing, mul_sum, Matrix.trace_sum]

theorem pairing_proj (Sec : LaxData.Sectors A.T) (i : Fin (Sec.k + 1)) :
    pairing (Sec.P i X) Y = pairing X (Sec.P i Y) := Sec.selfadj i X Y

theorem pairing_ad (t : Fin N) :
    pairing (adM (A.T t) X) Y = pairing X (adM (A.T t) Y) := by
  simp only [pairing, ad_apply, conjTranspose_sub, conjTranspose_mul, A.herm,
    sub_mul, mul_sub, Matrix.trace_sub, Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (A.T t) (Xᴴ * Y), Matrix.mul_assoc]

theorem blkM_star {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix (α × ι) (α × ι) ℂ) (a b : ι) :
    blkM Mᴴ a b = (blkM M b a)ᴴ := by ext; rfl

theorem blkM_jointCas (M : Cell α d) (a b : Fin d) :
    blkM (jointCas A M) a b = A.cas (blkM M a b) := by
  simp only [jointCas_apply, ad_apply, leftSpin, auxHom_apply, blkM_sum,
    blkM_sub, blkM_kron_mul, blkM_mul_kron, Rep.cas]

/-- Adjoint spin action weighted by one matrix entry of a site generator. -/
def spinEntry (a b : Fin d) : Module.End ℂ (Matrix α α ℂ) :=
  ∑ t, (S.V.T t a b) • adM (A.T t)

theorem spinEntry_apply (a b : Fin d) :
    spinEntry A a b X = ∑ t, (S.V.T t a b) • adM (A.T t) X := by
  simp only [spinEntry, LinearMap.sum_apply, LinearMap.smul_apply]

theorem pairing_spin (a b : Fin d) : pairing (spinEntry A a b X) Y =
    pairing X (spinEntry A b a Y) := by
  rw [spinEntry_apply, spinEntry_apply, pairing_sum, pairing_sum']
  refine sum_congr rfl fun t _ => ?_
  rw [pairing_smul, pairing_smul', pairing_ad, ← Matrix.conjTranspose_apply, S.V.herm]

theorem spinEntry_sector (Sec : LaxData.Sectors A.T) (i : Fin (Sec.k+1)) (a b : Fin d) :
    Sec.P i (spinEntry A a b X) = spinEntry A a b (Sec.P i X) := by
  simp only [spinEntry_apply, map_sum, map_smul, Sec.P_adM]

theorem blkM_mix (M : Cell α d) (a b : Fin d) :
    blkM (mix A M) a b = ∑ t, spinEntry A a t (blkM M t b) := by
  simp only [mix_apply, leftSpin, rightSpin, auxHom_apply, siteHom_apply, blkM_sum,
    blkM_onekron_mul, ad_apply, blkM_sub, blkM_kron_mul, blkM_mul_kron, spinEntry_apply]
  exact Finset.sum_comm

theorem blkM_mix_aux (a b : Fin d) :
    blkM (mix A (auxHom α _ X)) a b = spinEntry A a b X := by
  rw [blkM_mix, auxHom_apply, Finset.sum_eq_single b]
  · rw [blkM_kron, Matrix.one_apply_eq, one_smul]
  · intro j _ hj
    rw [blkM_kron, Matrix.one_apply_ne hj, zero_smul, map_zero]
  · simp

theorem pairing_mix₂ (a b : Fin d) :
    pairing (blkM (mix A (mix A (auxHom α _ X))) a b) Y =
    pairing X (blkM (mix A (mix A (auxHom α _ Y))) b a) := by
  rw [blkM_mix, blkM_mix, pairing_sum, pairing_sum']
  refine sum_congr rfl fun t _ => ?_
  rw [blkM_mix_aux, blkM_mix_aux, pairing_spin, pairing_spin]

theorem pairing_left (Z : Cell α d) (hz : Zᴴ = Z) (a b : Fin d) :
    pairing (blkM Z a b * X) Y = pairing X (blkM Z b a * Y) := by
  rw [pairing, pairing, conjTranspose_mul, ← blkM_star, hz, Matrix.mul_assoc]

end Kpz.ThermalRegister
