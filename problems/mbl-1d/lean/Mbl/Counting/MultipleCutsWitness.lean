module

public import Mbl.Counting.MultipleCutsTail
public import Mbl.Counting.RarePatternEntropy

/-!
# Testing many cuts with a common vector

The positive contraction at each cut gives a test on one vector. A
small energy uncertainty controls the error of the time average. If
the average squared Schmidt weight is too large, the sum of the test
expectations must also be large. An exponential moment bound for
their sum then controls the number of such vectors.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.MultipleCuts

open Finset Real

variable {α ι : Type*} {s : Finset α} {C B F d L δ T η : ℝ}

/-- An exponentially small locality error can be included in the
power remainder when the exponent is at most one. -/
theorem local_error {a h z : ℝ} (ha : 0 < a) (hL : 1 ≤ L) (hδ : δ ≤ 1)
    (hF : 0 ≤ F) (he : |h-z| ≤ F*exp (-(a*L))) : h ≤ z + (F/a)*L^(-δ) := by
  have hp := zero_lt_one.trans_le hL
  have hr : 1/L ≤ L^(-δ) := by
    rw [one_div,← rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le hL (by linarith)
  have hu : exp (-(a*L)) ≤ 1/(a*L) := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith [add_one_le_exp (a*L)])
  have hf : F*exp (-(a*L)) ≤ (F/a)*L^(-δ) := by
    refine (mul_le_mul_of_nonneg_left hu hF).trans ?_
    rw [show F*(1/(a*L)) = F/a * (1/L) by field_simp]
    exact mul_le_mul_of_nonneg_left hr (by positivity)
  linarith [(abs_le.mp he).2]

/-- The coefficient multiplying the local test and the power remainder
after squaring a one-cut Schmidt estimate. -/
def cost (C F d : ℝ) := 2*C^2*(1+F+d^2)

theorem cost_pos (hC : 0 < C) (hF : 0 ≤ F) (d : ℝ) : 0 < cost C F d := by
  unfold cost
  positivity

/-- The time T can be any positive number at most d L. Uniformly for
vectors of energy uncertainty at most L to the power −1−δ/2, squaring
costs at most a constant times L to the power −δ. -/
theorem witness_square {h z y : ℝ} (hL : 0 < L) (hF : 0 ≤ F)
    (ht : 0 ≤ T) (ht' : T ≤ d*L) (he : 0 ≤ η) (he' : η ≤ L^(-1-δ/2))
    (hh : 0 ≤ h) (hz : 0 ≤ z) (hy : 0 ≤ y)
    (hlocal : h ≤ z + F*L^(-δ)) (hs : y ≤ C*(√h + T*η)) :
    y^2 ≤ cost C F d * (z + L^(-δ)) := by
  have hd := ht.trans ht'
  have hp : 0 < L^(-δ) := by positivity
  have hu : T*η ≤ d*L^(-(δ/2)) := by
    refine (mul_le_mul ht' he' he hd).trans_eq ?_
    rw [mul_assoc,show -(δ/2) = 1 + (-1-δ/2) by ring,rpow_add hL,rpow_one]
  have h₁ : (T*η)^2 ≤ d^2*L^(-δ) := by
    refine (pow_le_pow_left₀ (by positivity) hu 2).trans_eq ?_
    rw [mul_pow, sq (L^(-(δ/2))),← rpow_add hL,show -(δ/2)+-(δ/2) = -δ by ring]
  have h₂ : (√h+T*η)^2 ≤ 2*(h+(T*η)^2) := by
    nlinarith only [sq_nonneg (√h - T*η),sq_sqrt hh]
  refine (pow_le_pow_left₀ hy hs 2).trans ?_
  rw [mul_pow, cost, show 2*C^2*(1+F+d^2)*(z+L^(-δ)) =
      C^2*(2*((1+F+d^2)*(z+L^(-δ)))) by ring]
  refine mul_le_mul_of_nonneg_left (h₂.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)))
    (sq_nonneg C)
  linarith only [hlocal,h₁,hp,mul_nonneg hF hz,mul_nonneg (sq_nonneg d) hz]

/-- A threshold for the mean of the squared Schmidt weights. -/
def threshold (B C : ℝ) := B*((exp 1-1)*C+2)

theorem threshold_pos (hB : 0 < B) (hC : 0 ≤ C) : 0 < threshold B C := by
  have : 0 ≤ exp 1-1 := sub_nonneg.mpr (one_le_exp zero_le_one)
  unfold threshold
  positivity

theorem threshold_test {x : ℝ} {τ y z : α → ℝ} (hs : s.Nonempty)
    (hB : 0 < B) (hτ : ∀ j ∈ s, τ j ≤ C*x)
    (hy : ∀ j ∈ s, (y j)^2 ≤ B*(z j+x))
    (hlarge : threshold B C * x < (∑ j ∈ s, (y j)^2) / s.card) :
    (exp 1-1)*(∑ j ∈ s, τ j) + s.card*x ≤ ∑ j ∈ s, z j := by
  have hp : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr hs
  have hm := sum_le_sum hy
  have ht := sum_le_sum hτ
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at hm
  rw [sum_const,nsmul_eq_mul] at ht
  rw [threshold,lt_div_iff₀ hp] at hlarge
  apply le_of_mul_le_mul_left _ hB
  have h₁ := mul_le_mul_of_nonneg_left ht
    (mul_nonneg hB.le (sub_nonneg.mpr (one_le_exp zero_le_one)))
  linarith only [h₁,hm,hlarge]

variable [Fintype ι] {w : ι → ℝ} {G D p N ε : ℝ}

/-- A family may be incomplete. Its number of exceptions is compared
to the dimension of the prescribed space. -/
def exceptions (s : Finset α) (y : α → ι → ℝ) (q : ℝ) : Finset ι :=
  univ.filter fun i => q < (∑ j ∈ s, y j i ^ 2) / s.card

/-- The score can be any family of test expectations satisfying the
one-cut estimates and the joint exponential moment bound. -/
theorem exceptional_family {τ : α → ℝ} {y z : α → ι → ℝ} (hs : s.Nonempty)
    (hB : 0 < B) (hD : 0 ≤ D) (hG : 0 < G) (hN : 0 < N)
    (hw : ∀ i, 0 ≤ w i) (hmin : ∀ i, G*N^(-p) ≤ D*w i)
    (hτ : ∀ j ∈ s, τ j ≤ C*L^(-δ))
    (hy : ∀ j ∈ s, ∀ i, (y j i)^2 ≤ B*(z j i+L^(-δ)))
    (hmgf : ∑ i, w i * exp (∑ j ∈ s, z j i) ≤ exp ((exp 1-1)*(∑ j ∈ s, τ j)))
    (hr : N^(1-ε) + p*log N - log G ≤ s.card*L^(-δ)) :
    ((exceptions s y (threshold B C * L^(-δ))).card:ℝ) ≤ D*exp (-(N^(1-ε))) := by
  refine exceptional_count hD hG hN hw hmin hmgf _ ?_ hr
  intro i hi
  exact threshold_test (y := fun j => y j i) hs hB hτ (fun j hj => hy j hj i) (mem_filter.mp hi).2

/-- Outside the exceptional set, nearly every selected cut has
min-entropy larger than one quarter of δ log L. -/
theorem typical {y : α → ι → ℝ} {i : ι} (hs : s.Nonempty) (hL : 0 < L)
    (hi : i ∉ exceptions s y (C*L^(-δ))) :
    ((RarePattern.large s (fun j => y j i) L (δ/4)).card:ℝ) / s.card ≤ C*L^(-(δ/2)) := by
  simp only [exceptions,mem_filter,mem_univ,true_and,not_lt] at hi
  simpa only [show δ-2*(δ/4) = δ/2 by ring] using
    RarePattern.square_fraction (w := fun j => y j i) (a := δ/4) hs hL hi

/-- At least one selected cut gives the full square-root bound. -/
theorem best_cut {y : α → ι → ℝ} {i : ι} (hs : s.Nonempty) (hL : 0 < L) (hC : 0 ≤ C)
    (hi : i ∉ exceptions s y (C*L^(-δ))) :
    ∃ j ∈ s, y j i ≤ √C * L^(-(δ/2)) := by
  simp only [exceptions,mem_filter,mem_univ,true_and,not_lt] at hi
  have hp : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr hs
  rw [div_le_iff₀ hp,mul_comm,← nsmul_eq_mul,← sum_const] at hi
  obtain ⟨j,hj,he⟩ := exists_le_of_sum_le hs hi
  refine ⟨j,hj,le_of_sq_le_sq (he.trans_eq ?_) (by positivity)⟩
  rw [mul_pow,sq_sqrt hC, sq (L^(-(δ/2))),← rpow_add hL,show -(δ/2)+-(δ/2) = -δ by ring]

end Mbl.Counting.MultipleCuts
