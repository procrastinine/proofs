import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Integrating a local bound with a simple endpoint singularity

For a map into a metric space, a local distance bound with cost
proportional to the reciprocal distance from the right endpoint
sums to a logarithm. The radius of local validity need only be
positive on the fixed problem.
-/

noncomputable section

open Set

namespace Kpz.Profile.Scatter

variable {x y δ C : ℝ}

lemma strip_log_step (hxy : x ≤ y) (hy : y < 1) (h : y-x ≤ 1-y) :
    (y-x)/(1-y) ≤ 2*(Real.log (1-x) - Real.log (1-y)) := by
  have ha := sub_pos.mpr (hxy.trans_lt hy)
  have hb := sub_pos.mpr hy
  have he := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at he
  have h₁ : (y-x)/(1-x) ≤ Real.log (1-x) - Real.log (1-y) := by
    have h₂ : (1-y)/(1-x) - 1 = -((y-x)/(1-x)) := by field_simp; ring
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (by norm_num))
  rw [← mul_div_assoc,div_le_div_iff₀ hb ha]
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 2*(1-y)-(1-x) by linarith)]

lemma distance_log {E : Type} [PseudoMetricSpace E] (f : Ico (0:ℝ) 1 → E)
    (hC : 0 ≤ C) (hδ : 0 < δ)
    (hf : ∀ x y : Ico (0:ℝ) 1, x.val ≤ y.val → y.val-x.val ≤ δ →
      dist (f x) (f y) ≤ C*((y.val-x.val)/(1-y.val)))
    (t : Ico (0:ℝ) 1) :
    dist (f ⟨0,by simp⟩) (f t) ≤ 2*C*(-Real.log (1-t.val)) := by
  let r := min δ (1-t.val)
  have hr : 0 < r := lt_min hδ (sub_pos.mpr t.2.2)
  obtain ⟨N,hN⟩ := exists_nat_gt (1/r)
  have hn : 0 < (N:ℝ) := (by positivity : 0 < 1/r).trans hN
  let l := t.val/N
  have hl : 0 ≤ l := div_nonneg t.2.1 hn.le
  have hu : l ≤ r := by
    rw [show l = t.val / N by rfl,div_le_iff₀ hn,mul_comm]
    exact (t.2.2.trans ((div_lt_iff₀ hr).mp hN)).le
  have hNl : (N:ℝ)*l = t.val := mul_div_cancel₀ _ hn.ne'
  have hi (i : ℕ) (h : i ≤ N) : i*l ≤ t.val := by
    conv_rhs => rw [← hNl]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hl
  let P (i : ℕ) (h : i ≤ N) : Ico (0:ℝ) 1 :=
    ⟨i*l, by positivity, (hi i h).trans_lt t.2.2⟩
  have e₀ : (⟨0,by simp⟩ : Ico (0:ℝ) 1) = P 0 (Nat.zero_le _) := Subtype.ext (by simp [P])
  have e₁ : t = P N le_rfl := Subtype.ext hNl.symm
  have H (i : ℕ) (h : i ≤ N) :
      dist (f ⟨0,by simp⟩) (f (P i h)) ≤ 2*C*(-Real.log (1-(P i h).val)) := by
    induction i with
    | zero => rw [← e₀]; simp
    | succ i ih =>
      have h' := Nat.le_of_succ_le h
      have hd : (P (i+1) h).val - (P i h').val = l := by
        dsimp only [P]
        rw [Nat.cast_succ,add_mul,one_mul,add_sub_cancel_left]
      have hm : (P i h').val ≤ (P (i+1) h).val := by linarith
      have hy := (P (i+1) h).2.2
      have hld := hu.trans (min_le_left _ _)
      have hlt := hu.trans (min_le_right _ _)
      have he := strip_log_step hm hy (by
        rw [hd]
        exact hlt.trans (sub_le_sub le_rfl (hi (i+1) h)))
      refine (dist_triangle _ (f (P i h')) _).trans ?_
      refine (add_le_add (ih h') ((hf _ _ hm (hd.le.trans hld)).trans
        (mul_le_mul_of_nonneg_left he hC))).trans_eq ?_
      ring
  simpa only [← e₁] using H N le_rfl

end Kpz.Profile.Scatter
