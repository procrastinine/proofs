import Kpz.Profile.ScatterLift
import Kpz.Profile.CoherentSchur

/-!
# The commutant of the lifted unitary action

Two lifts of one unitary differ by a scalar, since their ratio acts
trivially on every generator. It follows that one may test the
commutant on an arbitrary choice of lifts. Restriction to exponential
curves and differentiation then reduce it to the infinitesimal
commutant on the rectangular module.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.LaxFamily Kpz.Singlet

namespace Kpz.Profile.Scatter.RectangleModule

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d a s : ℕ}
  {R : RectangleModule ι d a s} {u : unitaryGroup (Fin d) ℂ}
  {U V : unitaryGroup ι ℂ}

lemma Lift.phase (h : R.Lift u U) (g : R.Lift u V) : ∃ c : ℂ, V.val = c • U.val := by
  have comm (M : Matrix (Fin d) (Fin d) ℂ) :
      Commute (U.valᴴ * V.val) (R.action M) := by
    have hm := (h M).symm.trans (g M)
    unfold rotate at hm
    have hU : U.valᴴ * U.val = 1 := UnitaryGroup.star_mul_self U
    have hV : V.valᴴ * V.val = 1 := UnitaryGroup.star_mul_self V
    have e := congrArg (fun Y => U.valᴴ * Y * V.val) hm
    simp only [← Matrix.mul_assoc, hU, Matrix.one_mul] at e
    rw [Matrix.mul_assoc _ V.valᴴ V.val, hV, Matrix.mul_one,
      Matrix.mul_assoc (R.action M)] at e
    exact e.symm
  obtain ⟨c, hc⟩ := R.commutant (U.valᴴ * V.val) fun i j => by
    simpa only [R.action_single, one_smul] using comm (Matrix.single j i 1)
  have hu : U.val * U.valᴴ = 1 := mul_eq_one_comm.mp (UnitaryGroup.star_mul_self U)
  refine ⟨c, ?_⟩
  rw [← Matrix.mul_one U.val, ← Matrix.mul_smul, ← hc, ← Matrix.mul_assoc, hu, Matrix.one_mul]

variable (R)

def chosenLift (u : unitaryGroup (Fin d) ℂ) := (R.lift_exists u).choose

lemma is_lift (u : unitaryGroup (Fin d) ℂ) : R.Lift u (R.chosenLift u) :=
  (R.lift_exists u).choose_spec

variable {M : Matrix ι ι ℂ} (hM : ∀ u, Commute M (R.chosenLift u).val)

include hM

lemma commute_herm {H : Matrix (Fin d) (Fin d) ℂ} (hH : Hᴴ = H) :
    Commute M (R.action H) := by
  refine (comm_of_fixed (R.action_herm hH) (M := M) fun t => ?_).symm
  let u : unitaryGroup (Fin d) ℂ := ⟨expI H t, expI_mem_unitary hH t⟩
  obtain ⟨c, hc⟩ := (R.is_lift u).phase (R.lift_exp hH t)
  change expI (R.action H) t = c • (R.chosenLift u).val at hc
  have h : Commute M (expI (R.action H) t) := by rw [hc]; exact (hM u).smul_right _
  rw [← h.eq, Matrix.mul_assoc, expI_conjTranspose (R.action_herm hH),
    expI_mul_neg, Matrix.mul_one]

lemma commute_action (H : Matrix (Fin d) (Fin d) ℂ) : Commute M (R.action H) := by
  have h₁ := R.commute_herm hM (H := H + Hᴴ)
    (by rw [conjTranspose_add, conjTranspose_conjTranspose, add_comm])
  have h₂ := R.commute_herm hM (H := Complex.I • (H - Hᴴ)) (by
    rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose, Complex.star_def,
      Complex.conj_I, neg_smul, ← smul_neg, neg_sub])
  have h₃ := h₂.smul_right (-Complex.I)
  rw [map_smul, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at h₃
  have g := (h₁.add_right h₃).smul_right ((2 : ℂ)⁻¹)
  rw [← map_add, add_add_sub_cancel, ← two_smul ℂ, map_smul,
    inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)] at g
  exact g

omit hM in
lemma lift_commutant : ScalarCommutant (fun u => (R.chosenLift u).val) := by
  intro T ht
  apply R.commutant
  intro i j
  simpa only [R.action_single, one_smul] using R.commute_action ht (Matrix.single j i 1)

end Kpz.Profile.Scatter.RectangleModule
