import Kpz.ThermalRegister.Transfer

/-!
# Stochasticity from rotational symmetry

Inserting the identity test after a whole block leaves the tracial
norm of every register matrix unchanged. The resulting transition
matrix is stochastic. The scalar sector is absorbing for every
physical density.
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalRegister

open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open Kpz.CurrentBound Kpz.Rows Kpz.Lax Kpz.LaxFamily Kpz.Setting Kpz.Yangian

variable {N d : ℕ} {S : Setting N d} {α : Type} [Fintype α] [DecidableEq α]
  (A : Rep S.𝔤 α)

variable {A} {Sec : LaxData.Sectors A.T}
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {U : Matrix (α × ι) (α × ι) ℂ} {P : Matrix ι ι ℂ}


variable [Nonempty α] [Nonempty ι]

theorem sector_witness (Sec : LaxData.Sectors A.T) (i : Fin (Sec.k+1)) :
    ∃ X, Sec.P i X ≠ 0 := by
  by_contra! h
  exact Sec.nonzero i (LinearMap.ext h)

theorem Symmetric.test_identity (h : Symmetric A U P) (Sec : LaxData.Sectors A.T)
    (X : Matrix α α ℂ) : pairing X (transfer U P LinearMap.id X) = pairing X X := by
  obtain ⟨T,ht,hp⟩ := h.spin
  have hα : (Fintype.card α:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hι : (Fintype.card ι:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hc : ntr (P * ptrA (vcj U (Xᴴ*X))) = ntr (Xᴴ*X) := by
    have hq := (channel_covariant P h.unitary ht hp).trace Sec
      (channel_one P h.unitary h.normalized) (Xᴴ*X)
    rw [channel, LinearMap.comp_apply, contract_ntr] at hq
    exact hq
  have hmul : vcj U (Xᴴ * X) = (vcj U X)ᴴ * vcj U X := by
    rw [vcj_star, vcj_apply, vcj_apply, vcj_apply, ← auxHom_apply, ← auxHom_apply,
      ← auxHom_apply, map_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ, mul_eq_one_comm.mp h.unitary, Matrix.one_mul]
  rw [hmul, ntr, ntr, Kpz.Rows.Finite.trace_mul_ptrA, Matrix.trace_mul_comm (siteHom α ι P),
    Matrix.mul_assoc, trace_vcj] at hc
  rw [pairing, pairing, transfer_apply, liftL_id]
  field_simp at hc
  exact hc

theorem Symmetric.row (h : Symmetric A U P) (Sec : LaxData.Sectors A.T)
    (i : Fin (Sec.k+1)) : ∑ j, kernel (A := A) Sec U P i j = 1 := by
  obtain ⟨X,hx⟩ := sector_witness Sec i
  have he := h.test_identity Sec (Sec.P i X)
  have hp : pairing (Sec.P i X) (Sec.P i X) ≠ 0 :=
    fun hz => hx (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hz)
  rw [← Sec.sum, map_sum, LinearMap.sum_apply] at he
  simp only [h.sector, pairing_sum', pairing_smul', ← Finset.sum_mul,
    ← Complex.ofReal_sum] at he
  apply Complex.ofReal_injective
  rw [Complex.ofReal_one]
  exact mul_right_cancel₀ hp (he.trans (one_mul _).symm)

theorem kernel_scalar (hu : Uᴴ * U = 1) (P : Matrix ι ι ℂ) {j : Fin (Sec.k+1)}
    (hj : j ≠ 0) : kernel (A := A) Sec U P 0 j = 0 := by
  have he (X : Matrix α α ℂ) : liftL (Sec.P j) (vcj U (Sec.P 0 X)) = 0 := by
    rw [Sec.P_zero_apply, vcj_apply, smul_kronecker, one_kronecker_one, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_one, hu, ← one_kronecker_one, ← liftLin_apply,
      map_smul, liftLin_apply, liftL_kron, Sec.P_one hj, zero_kronecker, smul_zero]
  simp [kernel, flow, he, ← ptrAL_apply, ntr]

theorem kernel_trace (Sec : LaxData.Sectors A.T) (U : Matrix (α × ι) (α × ι) ℂ)
    (i j : Fin (Sec.k+1)) :
    kernel (A := A) Sec U 1 i j = LaxData.pjl U (Sec.P i) (Sec.P j) := by
  have hα : (Fintype.card α:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [kernel, flow, Matrix.one_mul, ntr, Matrix.trace_sum, trace_ptrA, ← Finset.mul_sum,
    ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum,
    Fintype.sum_prod_type, LaxData.pjl, unit, vcj_apply, dim]
  rw [← mul_assoc _ (Fintype.card ι:ℝ)⁻¹, ← mul_assoc]
  congr 1
  field_simp

theorem hn_aux (X : Matrix α α ℂ) :
    hn (auxHom α ι X)^2 = (Fintype.card ι : ℝ) * hn X^2 := by
  rw [hn_sq, conjTranspose_auxHom, ← map_mul, auxHom_apply, Matrix.trace_kronecker,
    Matrix.trace_one, ← Complex.ofReal_natCast, mul_comm _ ((Fintype.card ι:ℝ):ℂ),
    Complex.re_ofReal_mul, hn_sq]

theorem kernel_singleton [NeZero d] (Sec : LaxData.Sectors A.T)
    {R : Gate α d} (hr : Rotates R A S.V) (i j : Fin (Sec.k+1)) :
    kernel (A := A) Sec (R.Ug (r := 1)) 1 i j = LaxData.pjl R.R (Sec.P i) (Sec.P j) := by
  have hh (X : Matrix α α ℂ) :
      hn (liftL (Sec.P j) (vcj (R.Ug (r := 1)) X))^2 =
        (Fintype.card (Cfg d 1):ℝ) * ∑ l,
          LaxData.pjl R.R (Sec.P l) (Sec.P j) * hn (Sec.P l X)^2 := by
    rw [vcj_apply, R.Ug_one, ← auxHom_apply, sector_law_site Sec R (D := S.V.T) (fun b => (hr b).eq)
      (SU_comm_auxHom (d := d) (0 : Fin 1) X), Finset.mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [auxHom_apply, liftL_kron, ← auxHom_apply, hn_aux, mul_left_comm]
  obtain ⟨X,hx⟩ := sector_witness Sec i
  have hg (b : Fin N) := sweep_commutes (hr b) 1
  have he := sector_law Sec (R.Ug_unitary (r := 1)).1 R.Ug_unitary.2
    (D := fun b => sumSpin (S.V.T b) 1) (fun b => (hg b).eq) j (Sec.P i X)
  rw [hh] at he
  have hc : (Fintype.card (Cfg d 1):ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hn : hn (Sec.P i X)^2 ≠ 0 := by
    intro h
    have h' := trace_self_eq_hn_sq (Sec.P i X)
    rw [h, Complex.ofReal_zero] at h'
    exact hx (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp h')
  have he' := mul_left_cancel₀ hc he
  rw [Finset.sum_eq_single i, Finset.sum_eq_single i, Sec.P_idem] at he'
  · rw [kernel_trace]
    exact mul_right_cancel₀ hn he'.symm
  · intro l _ hl
    simp [Sec.P_orth hl, hn_sq]
  · simp
  · intro l _ hl
    simp [Sec.P_orth hl, hn_sq]
  · simp

end Kpz.ThermalRegister
