module

public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith

/-!
# A maximum principle with an analytic exponential majorant

For a rectangle it is convenient to state the hypotheses separately
on its four sides. Only the majorant is exponentiated, so the function
being bounded may have zeros anywhere in the rectangle.
-/

@[expose] public section
noncomputable section

open Filter Topology
namespace Quench.Potts.HarmonicBox

open Metric Set Real

def box (a b c d : ℝ) := {z : ℂ | a ≤ z.re ∧ z.re ≤ b ∧ c ≤ z.im ∧ z.im ≤ d}

variable {a b c d : ℝ} {t : ℂ}

theorem closed : IsClosed (box a b c d) := by
  exact (isClosed_le continuous_const Complex.continuous_re).inter
    ((isClosed_le Complex.continuous_re continuous_const).inter
      ((isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le Complex.continuous_im continuous_const)))

theorem bounded : Bornology.IsBounded (box a b c d) := by
  refine (isBounded_iff_subset_closedBall 0).mpr ⟨(|a|+|b|)+(|c|+|d|), ?_⟩
  rintro z ⟨ha,hb,hc,hd⟩
  rw [mem_closedBall, dist_zero_right]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans
    (add_le_add (abs_le.mpr ⟨?_,?_⟩) (abs_le.mpr ⟨?_,?_⟩))
  · linarith [neg_le_abs a, abs_nonneg b]
  · linarith [le_abs_self b, abs_nonneg a]
  · linarith [neg_le_abs c, abs_nonneg d]
  · linarith [le_abs_self d, abs_nonneg c]

theorem sides (h : t ∈ frontier (box a b c d)) :
    t ∈ box a b c d ∧ (t.re = a ∨ t.re = b ∨ t.im = c ∨ t.im = d) := by
  rw [frontier, closed.closure_eq] at h
  obtain ⟨⟨ha,hb,hc,hd⟩,hnt⟩ := h
  refine ⟨⟨ha,hb,hc,hd⟩,?_⟩
  by_contra! he
  have h₁ := ha.lt_of_ne he.1.symm
  have h₂ := hb.lt_of_ne he.2.1
  have h₃ := hc.lt_of_ne he.2.2.1.symm
  have h₄ := hd.lt_of_ne he.2.2.2
  apply hnt
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds h₁),
    Complex.continuous_re.continuousAt.eventually (gt_mem_nhds h₂),
    Complex.continuous_im.continuousAt.eventually (lt_mem_nhds h₃),
    Complex.continuous_im.continuousAt.eventually (gt_mem_nhds h₄)] with z h₁ h₂ h₃ h₄
  exact ⟨le_of_lt h₁,le_of_lt h₂,le_of_lt h₃,le_of_lt h₄⟩

theorem maximum {f g : ℂ → ℂ}
    (hf : ∀ z ∈ box a b c d, DifferentiableAt ℂ f z)
    (hg : Differentiable ℂ g)
    (hb : ∀ z ∈ box a b c d, z.re = a ∨ z.re = b ∨ z.im = c ∨ z.im = d →
      ‖f z‖ ≤ exp (g z).re) (ht : t ∈ box a b c d) :
    ‖f t‖ ≤ exp (g t).re := by
  let F := fun z => f z * Complex.exp (-g z)
  have he (z : ℂ) : ‖F z‖ ≤ 1 ↔ ‖f z‖ ≤ exp (g z).re := by
    unfold F
    rw [norm_mul, Complex.norm_exp, Complex.neg_re,
      exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
  have hd : DifferentiableOn ℂ F (closure (box a b c d)) := by
    rw [closed.closure_eq]
    exact fun z hz => ((hf z hz).mul (hg.neg.cexp z)).differentiableWithinAt
  exact (he t).mp (Complex.norm_le_of_forall_mem_frontier_norm_le bounded hd.diffContOnCl
    (fun z hz => (he z).mpr (hb z (sides hz).1 (sides hz).2)) (subset_closure ht))

end Quench.Potts.HarmonicBox
end
