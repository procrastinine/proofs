import Kpz.Fluctuation.Prefix

/-!
# Differentiating spin exponentials in mean square

The difference quotient for a self-adjoint matrix is controlled by
its fourth moment. Two applications of the mean value inequality
give a bound independent of the dimension.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator ComplexConjugate

namespace Kpz.Fluctuation

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d : ℕ} [NeZero d]


open Kpz.Profile Kpz.Profile.Scatter

open Kpz.Setting Kpz.Experiment Filter Topology
open Kpz.Singlet (expI)
open scoped InnerProductSpace

variable {k n : ℕ} {L R : ℕ → ℕ}

open Kpz.TraceState Kpz.Singlet
open scoped Matrix.Norms.Frobenius

omit [Nonempty α] in
lemma derivative_shift {H : Mat α} (hh : Hᴴ = H) (t : ℝ) :
    ‖expI H t * H - H‖ ≤ ‖H^2‖ * |t| := by
  have hd (u : ℝ) : HasDerivAt (fun s => expI H s * H) (Complex.I • (expI H u * H^2)) u := by
    refine ((hasDerivAt_expI H u).mul_const H).congr_deriv ?_
    rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,sq]
  have hb (u : ℝ) : ‖Complex.I • (expI H u * H^2)‖ ≤ ‖H^2‖ := by
    rw [norm_I_smul,frob_unitary_mul (expI_unitary_left hh _)]
  have ht := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=fun s => expI H s * H) (s:=Set.univ) (fun u _ => (hd u).hasDerivWithinAt)
    (fun u _ => hb u) convex_univ (Set.mem_univ 0) (Set.mem_univ t)
  simpa only [expI_zero,one_mul,sub_zero,Real.norm_eq_abs] using ht

omit [Nonempty α] in
lemma linear_error {H : Mat α} (hh : Hᴴ = H) {t : ℝ} (ht : 0 ≤ t) :
    ‖(expI H t - 1) - t • (Complex.I • H)‖ ≤ t^2 * ‖H^2‖ := by
  let f : ℝ → Mat α := fun u => expI H u - u • (Complex.I • H)
  have hd (u : ℝ) : HasDerivAt f (Complex.I • (expI H u * H-H)) u := by
    have h₁ := (hasDerivAt_expI H u).sub ((hasDerivAt_id' u).smul_const (Complex.I • H))
    exact h₁.congr_deriv (by rw [one_smul,Matrix.mul_smul,smul_sub])
  have hb (u : ℝ) (hu : u ∈ Set.Icc 0 t) :
      ‖Complex.I • (expI H u * H-H)‖ ≤ ‖H^2‖*t := by
    rw [norm_I_smul]
    exact (derivative_shift hh u).trans (mul_le_mul_of_nonneg_left
      ((abs_of_nonneg hu.1).le.trans hu.2) (norm_nonneg _))
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=f) (s:=Set.Icc 0 t) (fun u _ => (hd u).hasDerivWithinAt)
    hb (convex_Icc _ _) (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht)
  simp only [f,zero_smul,expI_zero,sub_zero,Real.norm_eq_abs,abs_of_nonneg ht] at hm
  rw [sub_right_comm]
  exact hm.trans_eq (by ring)

omit [NeZero d] in
lemma mean_linear_error {H : ChainOp d n} (hh : Hᴴ = H) {t : ℝ} (ht : 0 ≤ t) :
    nrmA ((expI H t - 1) - (t:ℂ) • (Complex.I • H)) ≤ t^2 * nrmA (H^2) := by
  change n2 _ ≤ t^2*n2 (H^2)
  rw [n2_eq,n2_eq,Complex.coe_smul,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (linear_error hh ht) (Real.sqrt_nonneg _)

end Kpz.Fluctuation
