module

public import Quench.Matrices.SquareInterpolation
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A real curvature estimate for pointwise limits of Laplace transforms

Finite differences suffice. No differentiation through a limiting
measure or a varying mesh is needed.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Heat.Laplace

open Real

variable {a D V s t : ℝ}

theorem second_difference {P g : ℝ → ℝ} {v : ℝ}
    (h : ∀ x, HasDerivAt P (g x) x) (hd : HasDerivAt g v 0) (hv : v < V) (hV : 0 ≤ V) :
    ∃ a : ℝ, 0 < a ∧ P a + P (-a) - 2*P 0 ≤ 2*V*a^2 := by
  have hc : Continuous P := continuous_iff_continuousAt.mpr fun x => (h x).continuousAt
  have hh := hd.tendsto_slope_zero.eventually (gt_mem_nhds hv)
  simp only [zero_add, smul_eq_mul, inv_mul_eq_div] at hh
  obtain ⟨δ,hδ,hb⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hh)
  let a := δ/2
  have ha : 0 < a := half_pos hδ
  obtain ⟨x,hx,he⟩ := exists_hasDerivAt_eq_slope P g ha hc.continuousOn (fun x _ => h x)
  obtain ⟨y,hy,hf⟩ := exists_hasDerivAt_eq_slope P g (neg_neg_of_pos ha)
    hc.continuousOn (fun y _ => h y)
  rw [Set.mem_Ioo] at hx hy
  have hx' := hb (y := x) (by rw [Real.dist_eq,sub_zero,abs_of_pos hx.1];unfold a at hx;linarith)
    (show x ∈ ({0} : Set ℝ)ᶜ from hx.1.ne')
  have hy' := hb (y := y) (by rw [Real.dist_eq,sub_zero,abs_of_neg hy.2];unfold a at hy;linarith)
    (show y ∈ ({0} : Set ℝ)ᶜ from hy.2.ne)
  rw [sub_zero,eq_div_iff ha.ne'] at he
  rw [zero_sub,neg_neg,eq_div_iff ha.ne'] at hf
  have hx₀ := (div_lt_iff₀ hx.1).mp hx'
  have hy₀ := (div_lt_iff_of_neg hy.2).mp hy'
  have hg : g x - g y ≤ 2*V*a := by
    linarith [mul_le_mul_of_nonneg_left hx.2.le hV,mul_le_mul_of_nonneg_left hy.1.le hV]
  refine ⟨a,ha,?_⟩
  linarith [mul_le_mul_of_nonneg_right hg ha.le]

theorem twice_exp (x : ℝ) :
    x^2 ≤ 4 * (exp x + exp (-x) - 2) := by
  have hh (t : ℝ) (ht : 0 ≤ t) : t^2 ≤ 4 * (exp t + exp (-t) - 2) := by
    have ha : t/2 ≤ exp (t/2) - exp (-(t/2)) := by
      linarith [add_one_le_exp (t/2),exp_le_one_iff.mpr (show -(t/2) ≤ 0 by linarith)]
    have he := pow_le_pow_left₀ (show 0 ≤ t/2 by positivity) ha 2
    rw [sub_sq,sq (exp _),sq (exp _),mul_assoc 2,← exp_add,← exp_add,← exp_add,
      add_neg_cancel,exp_zero,add_halves,← neg_add,add_halves] at he
    linarith
  rcases le_total 0 x with hp|hp
  · exact hh x hp
  simpa only [neg_sq,neg_neg,add_comm] using hh (-x) (neg_nonneg.mpr hp)


theorem weighted_twice_exp {I : Type*} [Fintype I] (w x : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (a : ℝ) : a^2 * (∑ i, w i * (x i)^2) ≤
      4 * (value w x a + value w x (-a) - 2*value w x 0) := by
  simp only [value,zero_mul,exp_zero,mul_one,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  have h := mul_le_mul_of_nonneg_left (twice_exp (a*x i)) (hw i)
  rw [neg_mul]
  linarith

/-- A weak field needs only an upper bound on the limiting curvature and
the two endpoint values. The mesh at each approximation can be different. -/
theorem limit_small_field {P g : ℝ → ℝ} {v : ℝ}
    (h : ∀ x, HasDerivAt P (g x) x) (hd : HasDerivAt g v 0) (hv : v < V) (hV : 0 ≤ V)
    {I : ℕ → Type*} [∀ m, Fintype (I m)] (w x : ∀ m, I m → ℝ)
    (hw : ∀ m i, 0 ≤ w m i)
    (hl : ∀ t, Tendsto (fun m => value (w m) (x m) t) atTop (𝓝 (P t)))
    (ht : |t| ≤ s/2) (hp : P s ≤ D) (hm : P (-s) ≤ D) :
    P t ≤ P 0 + |t| * (8*V + (D+D)) := by
  obtain ⟨a,ha,he⟩ := second_difference h hd hv hV
  have hh : P t ≤ P 0 + |t| *
      (4 * (P a + P (-a) - 2*P 0) / a^2 + (P s + P (-s))) := by
    have hlim := ((((hl a).add (hl (-a))).sub ((hl 0).const_mul 2) |>.const_mul 4).div_const
        (a^2)).add ((hl s).add (hl (-s)))
    refine le_of_tendsto_of_tendsto (hl t) ((hl 0).add (hlim.const_mul |t|)) ?_
    filter_upwards with m
    have h₀ := sum_le_sum (s := univ) fun i _ =>
      mul_le_mul_of_nonneg_left (interpolate (x m i) ht) (hw m i)
    refine h₀.trans ?_
    have h₁ := (le_div_iff₀ (show 0 < a^2 by positivity)).mpr
      ((mul_comm _ _).le.trans (weighted_twice_exp (w m) (x m) (hw m) a))
    simp only [mul_add,mul_one,sum_add_distrib,value,zero_mul,exp_zero]
    simp_rw [mul_left_comm (w m _) |t|, ← mul_sum, ← mul_add]
    simp only [value,zero_mul,exp_zero,mul_one] at h₁
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add h₁ le_rfl) (abs_nonneg _))
  refine hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add ?_ (add_le_add hp hm)) (abs_nonneg _)))
  rw [div_le_iff₀ (by positivity)]
  linarith
end Quench.Heat.Laplace
end
