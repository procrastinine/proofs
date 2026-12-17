import Kpz.ThermalRegister.ThermalBlocks
import Kpz.ThermalTransport.RightMass

/-!
# Exact law for the register residual

For a spin invariant physical density the mass in nonscalar sectors
is a mixture of the killed row sums. The initial weights are the
squared Hilbert–Schmidt lengths of the sector projections.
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


variable (Sec U P) [Nonempty α] [Nonempty ι]

theorem scalar_residual (Z : Matrix (α × ι) (α × ι) ℂ) :
    liftL (Sec.P 0) (residual Z * siteHom α ι P) = 0 := by
  rw [lift_site, Sec.liftL_zero, residual_eq, ← ptrAL_apply, map_sub,
    ptrAL_apply, ptrAL_apply, Gate.ptrA_siteHomG, sub_self, map_zero, Matrix.zero_mul]

include Sec in
theorem trace_residual (X Y : Matrix (α × ι) (α × ι) ℂ) :
    trace ((residual X)ᴴ * (residual Y * siteHom α ι P)) =
      trace (Xᴴ * (residual Y * siteHom α ι P)) := by
  rw [residual_eq X, ← Sec.liftL_zero, conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub,
    Sec.trace_liftL, scalar_residual Sec, Matrix.mul_zero, Matrix.trace_zero, sub_zero]

theorem transfer_active (X Y : Matrix α α ℂ) :
    pairing X (transfer U P (sectorTest Sec (active (A := A) Sec)) Y) =
      (Fintype.card α:ℂ) * ntr (P * ptrA
        ((residual (vcj U X))ᴴ * residual (vcj U Y))) := by
  have hα : (Fintype.card α:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hι : (Fintype.card ι:ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [pairing, active_test, map_sub, LinearMap.sub_apply, transfer_apply, transfer_apply,
    liftL_id, Sec.liftL_zero, ← map_sub, ← Matrix.sub_mul, ← residual_eq,
    ntr, Kpz.Rows.Finite.trace_mul_ptrA, Matrix.trace_mul_comm (siteHom α ι P),
    Matrix.mul_assoc, trace_residual Sec, trace_vcj]
  field_simp

theorem test_weight (X : Matrix α α ℂ) (f : Fin (Sec.k+1) → ℝ) :
    (pairing X (sectorTest Sec f X)).re = ∑ i, f i * hn (Sec.P i X)^2 := by
  rw [sectorTest_apply, pairing_sum', Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [pairing_smul', Complex.re_ofReal_mul, hn_sq, ← pairing, pairing_proj A, Sec.P_idem]

theorem sector_squares (X : Matrix α α ℂ) : ∑ i, hn (Sec.P i X)^2 = hn X^2 := by
  have he := test_weight Sec X (fun _ => 1)
  simpa only [one_mul, sectorTest, Complex.ofReal_one, one_smul, Sec.sum,
    LinearMap.id_apply, pairing, hn_sq] using he.symm

variable {U P Sec} {e : ℕ} [NeZero e] {n : ℕ} {V : Joint α e n} {ρ : Obs e n}

theorem Symmetric.residual_law (h : Symmetric A V ρ) (Sec : LaxData.Sectors A.T)
    (X : Matrix α α ℂ) :
    (Fintype.card α:ℝ) * square (residual (vcj V X)) ρ =
      ∑ i, (∑ j, killed (A := A) Sec V ρ i j) * hn (Sec.P i X)^2 := by
  have he := congrArg Complex.re (transfer_active Sec V ρ X X)
  rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul,
    h.kill (show active (A := A) Sec 0 = 0 by simp [active]), test_weight] at he
  simp only [killed_active] at he
  exact he.symm

theorem Symmetric.residual_le (h : Symmetric A V ρ) (Sec : LaxData.Sectors A.T)
    {b : ℝ} (hb : ∀ i, ∑ j, killed (A := A) Sec V ρ i j ≤ b) (X : Matrix α α ℂ) :
    square (residual (vcj V X)) ρ ≤ b * hn X^2 := by
  apply le_trans (le_mul_of_one_le_left (square_nonneg _ _ h.positive)
    (show 1 ≤ (Fintype.card α : ℝ) by exact_mod_cast Fintype.card_pos (α := α)))
  rw [h.residual_law Sec, ← sector_squares Sec X, Finset.mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hb i) (sq_nonneg _)

theorem hn_unit (a b : α) : hn (Matrix.single a b (1:ℂ))^2 = 1 := by
  rw [hn_sq, ← pairing]
  change (pairing (unit (a,b)) _).re = 1
  rw [pairing_unit]
  simp

end Kpz.ThermalRegister
