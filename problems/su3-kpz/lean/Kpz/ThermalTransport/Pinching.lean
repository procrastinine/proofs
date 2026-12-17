import Kpz.ThermalTransport.JointBlock
import Kpz.ThermalState.BlockStack

/-!
# Register pinching and a dimension-only comparison

For a positive joint observable, replacing the register by its
normalized trace costs at most the square of the register dimension
in operator order. This bound requires no symmetry or stationarity of
the register.
-/

noncomputable section
open Matrix Kpz.Lax Kpz.CurrentBound Kpz.ThermalState Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.ThermalTransport.Auxiliary

variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

omit [DecidableEq α] [DecidableEq ι] in
theorem ptr_positive {M : Matrix (α × ι) (α × ι) ℂ} (h : 0 ≤ M) : 0 ≤ ptrA M := by
  rw [ptrA_blocks,← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.coe_smul]
  refine smul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => ?_)
  exact Matrix.nonneg_iff_posSemidef.mpr
    ((Matrix.nonneg_iff_posSemidef.mp h).submatrix fun i => (a,i))

omit [DecidableEq α] [DecidableEq ι] in
theorem ptr_mono {M N : Matrix (α × ι) (α × ι) ℂ} (h : M ≤ N) : ptrA M ≤ ptrA N := by
  change ptrAL M ≤ ptrAL N
  rw [← sub_nonneg,← map_sub]
  exact ptr_positive (sub_nonneg.mpr h)

omit [DecidableEq ι] in
private theorem two_sided {M : Matrix ι ι ℂ} (hm : 0 ≤ M) (P Q : Matrix ι ι ℂ) :
    P * M * Qᴴ + Q * M * Pᴴ ≤ P * M * Pᴴ + Q * M * Qᴴ := by
  have h := star_right_conjugate_nonneg hm (P-Q)
  rw [star_eq_conjTranspose,Matrix.conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.sub_mul,Matrix.sub_mul] at h
  rw [← sub_nonneg]
  exact le_trans h (le_of_eq (by abel))

omit [DecidableEq α] in
private theorem diagonal {M : Matrix ι ι ℂ} (hm : 0 ≤ M) (P : α → Matrix ι ι ℂ)
    (hp : ∑ a, P a = 1) :
    M ≤ (Fintype.card α : ℝ) • ∑ a, P a * M * (P a)ᴴ := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun a _ =>
    Finset.sum_le_sum (s := Finset.univ) fun b _ => two_sided hm (P a) (P b)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,
    ← Matrix.conjTranspose_sum,hp,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one,
    Finset.sum_const,Finset.card_univ] at h
  simp only [Matrix.mul_smul,← Finset.smul_sum] at h
  have e := smul_le_smul_of_nonneg_left h (show (0:ℝ) ≤ 1/2 by norm_num)
  rw [smul_add,← add_smul,add_halves,one_smul,smul_add,← add_smul,add_halves,one_smul] at e
  rw [Nat.cast_smul_eq_nsmul]
  exact e

theorem pinching [Nonempty α] {M : Matrix (α × ι) (α × ι) ℂ} (hm : 0 ≤ M) :
    M ≤ (Fintype.card α : ℝ)^2 • siteHom α ι (ptrA M) := by
  let U := (stdMU α).map (auxHom α ι)
  have hu (a b : α) : (U.E a b)ᴴ = U.E b a := by
    simp only [U,MU.map_E,stdMU_E,conjTranspose_auxHom,Matrix.conjTranspose_single,star_one]
  have hd : M ≤ (Fintype.card α:ℝ) • ∑ a, ∑ b, U.E a b * M * U.E b a := by
    refine (diagonal hm (fun a => U.E a a) U.sum_E).trans
      (smul_le_smul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (by positivity))
    rw [hu]
    exact Finset.single_le_sum (f := fun b => U.E a b * M * U.E b a) (fun b _ => by
      rw [← hu a b]
      exact star_right_conjugate_nonneg hm _) (Finset.mem_univ a)
  rw [← stdMU_ptr,MU.ptr,← Complex.ofReal_natCast,← Complex.ofReal_inv,
    Complex.coe_smul,smul_smul,sq,mul_assoc,mul_inv_cancel₀ (by positivity),mul_one]
  exact hd

end Kpz.ThermalTransport.Auxiliary
