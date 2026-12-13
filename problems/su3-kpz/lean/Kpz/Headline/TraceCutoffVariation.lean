import Kpz.Headline.TraceTransition
import Kpz.Profile.ScatterWeights

/-!
# First and second differences of the cutoff

At width scale M the first difference costs one inverse power of M.
For the sum of the two signed differences the first derivative cancels,
so we gain another power of M without estimating a third derivative.
-/

noncomputable section

open Set Real
open scoped ContDiff Topology

namespace Kpz.Headline.Static.Comparison

open Kpz.Profile.Scatter Kpz.Profile.Scatter.Cell

variable {M : ℝ} {C : Cutoff}

def Derivatives (C : Cutoff) : Prop :=
  ∀ x, |deriv C.c x| ≤ 16 ∧ |deriv (deriv C.c) x| ≤ 800

lemma derivatives_smooth : Derivatives smoothCutoff := by
  have h (x : ℝ) : deriv smoothCutoff.c x = -deriv Real.smoothTransition (2-x) := by
    have h' := ((Real.smoothTransition.contDiff (n:=1)).differentiable
      (by simp) (2-x)).hasDerivAt
    exact (h'.comp x ((hasDerivAt_id' x).const_sub 2)).deriv.trans (by simp)
  intro x
  have hu := transition_derivatives (2-x)
  refine ⟨by rw [h x,abs_neg]; exact hu.1,?_⟩
  have h' := (Real.smoothTransition.contDiff.differentiable_deriv_two (2-x)).hasDerivAt
  have he := (h'.comp x ((hasDerivAt_id' x).const_sub 2)).neg.deriv
  have h'' : deriv (deriv smoothCutoff.c) x = deriv (deriv Real.smoothTransition) (2-x) := by
    rw [funext h]
    exact he.trans (by simp)
  rw [h'']
  exact hu.2

lemma Derivatives.step (hc : Derivatives C) (hm : 0 < M) (s : ℝ) :
    |C.atScale M (s+1)-C.atScale M s| ≤ 16/M ∧
    |C.atScale M (s+1)+C.atScale M (s-1)-2*C.atScale M s| ≤ 1600/M^2 := by
  let z := s/M
  let h := M⁻¹
  have hh : 0 < h := inv_pos.mpr hm
  have hd (y : ℝ) : HasDerivAt C.c (deriv C.c y) y :=
    (C.smooth.differentiable (by simp) y).hasDerivAt
  have hd' (y : ℝ) : HasDerivAt (deriv C.c) (deriv (deriv C.c) y) y :=
    ((C.smooth.of_le (by simp : (2:WithTop ℕ∞) ≤ ∞)).differentiable_deriv_two y).hasDerivAt
  rw [Cutoff.atScale,Cutoff.atScale,Cutoff.atScale,add_div,sub_div,one_div]
  constructor
  · have hm' (y : ℝ) (_hy : y ∈ Icc z (z+h)) :=
      (hd y).hasDerivWithinAt (s:=Icc z (z+h))
    have hb (y : ℝ) (_hy : y ∈ Ico z (z+h)) : ‖deriv C.c y‖ ≤ 16 := by
      rw [Real.norm_eq_abs]
      exact (hc y).1
    have he := norm_image_sub_le_of_norm_deriv_le_segment' hm' hb (z+h)
      ⟨le_add_of_nonneg_right hh.le,le_rfl⟩
    rw [Real.norm_eq_abs,add_sub_cancel_left] at he
    exact he.trans_eq (div_eq_mul_inv _ _).symm
  have he := secondDifference_bound (x:=z) (A:=0) (B:=800) hh (by norm_num)
    (fun y _ => hd y) (fun y _ => hd' y) (fun y _ => by rw [sub_zero]; exact (hc y).2)
  rw [sub_zero,secondDifference,abs_div,abs_of_pos (sq_pos_of_pos hh),
    div_le_iff₀ (sq_pos_of_pos hh)] at he
  refine he.trans_eq ?_
  unfold h
  rw [inv_pow,div_eq_mul_inv]
  ring

end Kpz.Headline.Static.Comparison
