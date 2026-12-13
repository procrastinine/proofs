import Kpz.Profile.ScatterAction
import Kpz.Profile.ScatterInvariant
import Kpz.LaxFamily.ChargeConj

/-!
# Unitary conjugation on a rectangular module

Exponentiating the infinitesimal action lifts each physical unitary to
an auxiliary unitary. Equivariance of the infinitesimal action is enough
for the lift. There is no need to choose compatible logarithms.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.LaxFamily Kpz.Singlet
open scoped Matrix.Norms.Frobenius

namespace Kpz.Profile.Scatter.RectangleModule

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d a s : ℕ}
  (R : RectangleModule ι d a s)

lemma action_evo (H : Matrix (Fin d) (Fin d) ℂ) (τ : ℝ) (M : Matrix (Fin d) (Fin d) ℂ) :
    R.action (evo H τ M) = evo (R.action H) τ (R.action M) := by
  let Λ := R.action.toContinuousLinearMap
  have hY (t : ℝ) : HasDerivAt (fun t => R.action (evo H t M))
      (R.action (evo H t (Complex.I • (H * M - M * H)))) t :=
    (Λ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_evo H M t)
  have hG (t : ℝ) : HasDerivAt (fun t => evo (-R.action H) t (R.action (evo H t M))) 0 t := by
    refine (hasDerivAt_evo_comp (-R.action H) (hY t)).congr_deriv ?_
    rw [← evo_add]
    convert evo_zero_arg (-R.action H) t using 2
    rw [evo_commutator H, map_smul, R.action_bracket]
    simp only [Matrix.neg_mul, Matrix.mul_neg, sub_neg_eq_add, neg_add_eq_sub, smul_sub]
    abel
  have hconst := is_const_of_deriv_eq_zero (fun t => (hG t).differentiableAt)
    (fun t => (hG t).deriv) τ 0
  simp only [evo_zero_time, evo_neg_matrix] at hconst
  rw [← hconst, evo_evo, add_neg_cancel, evo_zero_time]

def Lift (u : unitaryGroup (Fin d) ℂ) (U : unitaryGroup ι ℂ) : Prop :=
  ∀ M, R.action (rotate u.val M) = rotate U.val (R.action M)

lemma action_herm {H : Matrix (Fin d) (Fin d) ℂ} (h : Hᴴ = H) :
    (R.action H)ᴴ = R.action H := by rw [← R.action_adjoint, h]

lemma lift_exp {H : Matrix (Fin d) (Fin d) ℂ} (h : Hᴴ = H) (t : ℝ) :
    R.Lift ⟨expI H t, expI_mem_unitary h t⟩
      ⟨expI (R.action H) t, expI_mem_unitary (R.action_herm h) t⟩ := by
  intro M
  simp only [rotate, expI_conjTranspose h, expI_conjTranspose (R.action_herm h)]
  exact R.action_evo H t M

lemma lift_exists (u : unitaryGroup (Fin d) ℂ) : ∃ U, R.Lift u U := by
  obtain ⟨H, hH, he⟩ := Kpz.Rep.exists_expI_eq u.val (mul_eq_one_comm.mp (UnitaryGroup.star_mul_self u))
  have h : u = ⟨expI H 1, expI_mem_unitary hH 1⟩ := Subtype.ext he.symm
  rw [h]
  exact ⟨_, R.lift_exp hH 1⟩

lemma unrotate {κ : Type} [Fintype κ] [DecidableEq κ] (u : unitaryGroup κ ℂ)
    (M : Matrix κ κ ℂ) : rotate u.val (rotate u⁻¹.val M) = M := by
  have h : u.val * u.valᴴ = 1 := mul_eq_one_comm.mp (UnitaryGroup.star_mul_self u)
  change rotate u.val (rotate u.valᴴ M) = M
  rw [rotate, rotate, conjTranspose_conjTranspose, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    h, Matrix.one_mul, Matrix.mul_assoc, h, Matrix.mul_one]

variable {R} {u : unitaryGroup (Fin d) ℂ} {U : unitaryGroup ι ℂ}

lemma Lift.inv (h : R.Lift u U) : R.Lift u⁻¹ U⁻¹ := by
  intro M
  have g := h (rotate u⁻¹.val M)
  rw [unrotate] at g
  rw [g]
  simpa only [inv_inv] using (unrotate U⁻¹ (R.action (rotate u⁻¹.val M))).symm

end Kpz.Profile.Scatter.RectangleModule
