import Kpz.CurrentBound.Create
import Kpz.Lax.Site

/-! # Normalized trace and Hilbert–Schmidt norm on a finite chain -/

noncomputable section

open Matrix Finset

namespace Kpz.CurrentBound

open Kpz.Lax

section

variable {A : Type*} [Ring A] [Algebra ℂ A] {d : ℕ} {U : MU A (Fin d)}

lemma ptr_E_blk [NeZero d] (o : Matrix (Fin d) (Fin d) ℂ) :
    U.ptr (∑ a, ∑ b, o a b • U.E a b) = ((d : ℂ)⁻¹ * trace o) • (1 : A) := by
  rw [U.ptr_sum]
  simp_rw [U.ptr_sum, U.ptr_smul, U.ptr_E, Fintype.card_fin, smul_ite, smul_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, smul_smul, Matrix.trace, diag_apply,
    Finset.sum_smul]
  rw [← Finset.sum_smul, Finset.mul_sum]
  congr 1; apply Finset.sum_congr rfl; intro a _; ring

end

variable {d r : ℕ} [NeZero d]

/-- The normalized Hilbert–Schmidt norm `nrm Y = τ(Y^*Y)^{1/2}` on `Alg_I`. -/
def nrmA (Y : Matrix (Cfg d r) (Cfg d r) ℂ) : ℝ := Real.sqrt ((trace (Yᴴ * Y)).re / (d : ℝ) ^ r)

lemma nrmA_eq (Y : Matrix (Cfg d r) (Cfg d r) ℂ) : nrmA Y = hn Y / Real.sqrt ((d : ℝ) ^ r) := by
  rw [nrmA, ← hn_sq, Real.sqrt_div' _ (by positivity), Real.sqrt_sq (hn_nonneg Y)]

lemma ptr_loc_self (j : Fin r) (o : Matrix (Fin d) (Fin d) ℂ) :
    (siteMU j).ptr (loc j o) = ((d : ℂ)⁻¹ * trace o) • (1 : Matrix (Cfg d r) (Cfg d r) ℂ) := by
  rw [loc_eq_sum, ptr_E_blk]

end Kpz.CurrentBound
