module

public import Quench.Pairings.Vectors
public import Quench.Pairings.Selection

/-!
# A positive family on noncrossing matchings with a marked cut
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Bethe.Pairings

open Four Matrix Real Set
open scoped Classical

variable {n : ℕ} [NeZero n] {c d : ℝ}

/-- Acting on functions of a matching, add each possible adjacent chord.
A loop across the cut has weight twice the cosine of half the twist. -/
def kernel (n : ℕ) [NeZero n] (c : ℝ) : Matrix (Live n) (Live n) ℝ := fun p q =>
  ∑ i, if move p i = q then wt p.val i c else 0

omit [NeZero n] in
theorem wt_pos (hc : |c| < 1/2) (p : State n) (i : Fin (2*n)) : 0 < wt p i c := by
  obtain ⟨hl,hr⟩ := abs_lt.mp hc
  have hp : 0 < cos (π*c) := cos_pos_of_mem_Ioo
    ⟨by nlinarith [pi_pos],by nlinarith [pi_pos]⟩
  unfold wt
  split_ifs <;> positivity

theorem kernel_pos (hc : |c| < 1/2) (p q : Live n) : 0 ≤ kernel n c p q := by
  apply sum_nonneg
  intro i _
  exact ite_nonneg (wt_pos hc _ _).le le_rfl

theorem kernel_linked (n : ℕ) [NeZero n] (hc : |c| < 1/2) : Perron.Linked (kernel n c) := by
  apply linked
  intro p i
  refine sum_pos' (fun j _ => ite_nonneg (wt_pos hc _ _).le le_rfl) ⟨i,mem_univ i,?_⟩
  simpa only [ite_true] using wt_pos hc p.val i

theorem kernel_half (p q : Live n) : 0 ≤ kernel n (1/2) p q := by
  apply sum_nonneg
  intro i _
  unfold wt
  rw [← mul_div_assoc, mul_one, cos_pi_div_two]
  split_ifs <;> norm_num

theorem kernel_mono (hc : 0 ≤ c) (h : c ≤ d) (hd : d ≤ 1/2) (p q : Live n) :
    kernel n d p q ≤ kernel n c p q := by
  have he := cos_le_cos_of_nonneg_of_le_pi (mul_nonneg pi_pos.le hc)
    (show π*d ≤ π by nlinarith [pi_pos]) (mul_le_mul_of_nonneg_left h pi_pos.le)
  apply sum_le_sum
  intro i _
  unfold wt
  split_ifs <;> linarith

theorem kernel_neg (n : ℕ) [NeZero n] (c : ℝ) : kernel n (-c) = kernel n c := by
  ext p q
  simp [kernel, wt]

theorem kernel_analytic (p q : Live n) (c : ℝ) : AnalyticAt ℝ (fun t => kernel n t p q) c := by
  unfold kernel
  refine univ.analyticAt_fun_sum fun i _ => ?_
  unfold wt
  split_ifs
  all_goals first | exact analyticAt_const |
    exact analyticAt_const.mul (analyticAt_cos.comp (analyticAt_const.mul analyticAt_id))

def polynomial (n : ℕ) [NeZero n] (c : ℝ) :=
  (kernel n c - candidate n (0,c) • (1 : Matrix (Live n) (Live n) ℝ)).det

theorem polynomial_analytic (n : ℕ) [NeZero n] (hc : |c| < 1/2) :
    AnalyticAt ℝ (polynomial n) c := by
  have he := candidate_twist_analytic n (γ := 0) le_rfl (by positivity) hc
  unfold polynomial
  simp only [Matrix.det_apply',Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  refine univ.analyticAt_fun_sum fun σ _ => analyticAt_const.mul ?_
  exact univ.analyticAt_fun_prod fun i _ =>
    (kernel_analytic _ _ _).sub (he.mul analyticAt_const)

end Quench.Bethe.Pairings
end
