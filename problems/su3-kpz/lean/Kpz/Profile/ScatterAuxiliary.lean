import Kpz.Profile.ScatterCasimir

/-!
# The rectangular auxiliary representation in a defining SU(d) basis

An orthonormal basis of the traceless site matrices determines the
rectangular action up to its central character. The normalized trace
form gives the required invariant inner product on the generators.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily

namespace Kpz.Profile.Scatter.RectangleModule

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n d a s : ℕ} [NeZero d]
  (R : RectangleModule ι d a s) (S : Kpz.LaxFamily.Setting n d) (hS : IsDefiningSU S) (ha : a ≤ d)

section

include hS ha

lemma action_decomposition (M : Matrix (Fin d) (Fin d) ℂ) :
    R.action M =
      (∑ b, (2 * trace (S.V.T b * M)) • R.action (S.V.T b)) +
        ((trace M / d) * ((a : ℂ) * s)) • (1 : Matrix ι ι ℂ) := by
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have ht : trace (M - (trace M / d) • 1) = 0 := by
    rw [trace_sub, trace_smul, smul_eq_mul, trace_one, Fintype.card_fin,
      div_mul_cancel₀ _ hd, sub_self]
  have e := congrArg R.action (hS.complete _ ht)
  rw [map_sub, map_smul, R.action_one ha, smul_smul, map_sum] at e
  simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_smul,
    hS.1, smul_zero, sub_zero, map_smul] at e
  exact sub_eq_iff_eq_add.mp e

lemma action_commutant (T : Matrix ι ι ℂ)
    (h : ∀ b, T * R.action (S.V.T b) = R.action (S.V.T b) * T) :
    ∃ c : ℂ, T = c • 1 := by
  apply R.commutant
  intro i j
  rw [← R.action_unit, R.action_decomposition S hS ha]
  refine Commute.add_right ?_ ((Commute.one_right _).smul_right _)
  apply Commute.sum_right
  intro b _
  exact (show Commute T (R.action (S.V.T b)) from h b).smul_right _

end

def aux : Kpz.LaxFamily.Rep S.𝔤 ι where
  T b := R.action (S.V.T b)
  herm b := R.action_herm (S.V.herm b)
  comm b c := by
    rw [← R.action_bracket, S.V.comm, map_smul, map_sum]
    simp only [map_smul]
  irred := R.action_commutant S hS ha
  cT := traceFactor d a s / 2
  trace_orth b c := by
    rw [R.ntr_action ha S.two_le (hS.1 c), hS.2.1 b c]
    split_ifs <;> push_cast <;> ring

lemma aux_T (b : Fin n) : (R.aux S hS ha).T b = R.action (S.V.T b) := rfl

lemma aux_act (y : Fin n → ℝ) :
    (R.aux S hS ha).act y = R.action (S.V.act y) := by
  simp only [Rep.act, R.aux_T S hS ha, map_sum, map_smul]

end Kpz.Profile.Scatter.RectangleModule
