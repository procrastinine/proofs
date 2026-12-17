import Kpz.ThermalCurrent.VertexBlocks

/-!
# Operator contraction for a correlated physical state

A positive density on a physical interval gives a partial expectation
on all the remaining registers. A single Schwarz inequality makes
this expectation contractive regardless of the number of spectators.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d n : ℕ} {G : LieAlg N} {A : Rep G α} {V : Rep G (Fin d)}

open Kpz.Rows.Finite

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {M : Matrix (α × ι) (α × ι) ℂ} {U Y : Matrix ι ι ℂ}

open scoped MatrixOrder ComplexOrder

variable {P : Matrix ι ι ℂ} {D : Matrix (α × ι) (α × ι) ℂ}

theorem trR_nonnegative (h : 0 ≤ M) : 0 ≤ trR M := by
  have he : trR M = ptrA (M.submatrix (Prod.swap : ι × α → α × ι) Prod.swap) := by
    ext a b
    rw [trR_apply]
    rfl
  rw [he]
  exact ptr_positive (Matrix.nonneg_iff_posSemidef.mpr
    ((Matrix.nonneg_iff_posSemidef.mp h).submatrix _))

theorem contract_nonnegative (hp : 0 ≤ P) (h : 0 ≤ M) : 0 ≤ contract P M := by
  let L := CFC.sqrt P
  have hl : Lᴴ = L := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg P)
  have he : L * L = P := CFC.sqrt_mul_sqrt_self P hp
  have ha := trR_nonnegative (sandwich_nonneg h (siteHom α ι L))
  rw [conjTranspose_siteHom,hl,siteHom_apply L,← trR_one_kron_comm,← Matrix.mul_assoc,
    ← mul_kronecker_mul,Matrix.one_mul,he] at ha
  exact ha

theorem contract_mono (hp : 0 ≤ P) (h : M ≤ D) : contract P M ≤ contract P D := by
  rw [← sub_nonneg,← map_sub]
  exact contract_nonnegative hp (sub_nonneg.mpr h)

theorem contract_schwarz (hp : 0 ≤ P) (hn : ntr P = 1) (M : Matrix (α × ι) (α × ι) ℂ) :
    (contract P M)ᴴ * contract P M ≤ contract P (Mᴴ * M) := by
  have hh : Pᴴ = P := IsSelfAdjoint.of_nonneg hp
  have hs := contract_star P M
  rw [hh] at hs
  let X := contract P M
  have h := contract_nonnegative hp (star_mul_self_nonneg (M - auxHom α ι X))
  rw [star_eq_conjTranspose,conjTranspose_sub,conjTranspose_auxHom,Matrix.sub_mul,
    Matrix.mul_sub,Matrix.mul_sub,map_sub,map_sub,map_sub,contract_left,contract_right,
    contract_left,contract_aux,hn,one_smul,hs] at h
  unfold X at h
  rw [sub_self,sub_zero] at h
  exact sub_nonneg.mp h

theorem contract_norm (hp : 0 ≤ P) (hn : ntr P = 1) (M : Matrix (α × ι) (α × ι) ℂ) :
    ‖contract P M‖ ≤ ‖M‖ := by
  have h := (contract_schwarz hp hn M).trans (contract_mono hp (upper_sq le_rfl))
  rw [← Complex.coe_smul,map_smul,← map_one (auxHom α ι),contract_aux,hn,one_smul,
    Complex.coe_smul] at h
  have ht := norm_of_upper (show 0 ≤ (contract P M)ᴴ * contract P M from
    star_mul_self_nonneg (contract P M)) (sq_nonneg ‖M‖) h
  rw [Matrix.l2_opNorm_conjTranspose_mul_self,← sq] at ht
  exact le_of_sq_le_sq ht (norm_nonneg _)

end Kpz.ThermalCurrent
