module

public import Quench.Matrices.GramExponential

/-!
# Finite Laplace transforms at a smaller field

An estimate at both signs of one field and a second moment bound
control the change at every field of at most half that size. Large
moments then trade any polynomial loss in the Laplace transform
for an arbitrarily small loss in the second moment.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Heat.Laplace

open Real

variable {s t D R : ℝ} {X : Type*} [Fintype X]

def value (w x : X → ℝ) (s : ℝ) := ∑ i, w i * exp (s * x i)

theorem exp_two (x : ℝ) (ht : |t| ≤ s) :
    exp (t * x) ≤ exp (s*x) + exp (-s*x) := by
  have h : t * x ≤ s * |x| := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ht (abs_nonneg x)
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx] at h
    exact (exp_le_exp.mpr h).trans (le_add_of_nonneg_right (exp_pos _).le)
  rw [abs_of_nonpos hx, mul_neg, ← neg_mul] at h
  exact (exp_le_exp.mpr h).trans (le_add_of_nonneg_left (exp_pos _).le)

theorem interpolate (x : ℝ) (ht : |t| ≤ s/2) :
    exp (t*x) ≤ 1 + |t| * (x^2 + (exp (s*x) + exp (-s*x))) := by
  have hb := mul_le_mul_of_nonneg_right (add_one_le_exp (-(t*x))) (exp_pos (t*x)).le
  rw [← exp_add, neg_add_cancel, exp_zero] at hb
  have ha := (le_abs_self (t*x)).trans_eq (abs_mul _ _)
  have he : exp (t*x)^2 ≤ exp (s*x) + exp (-s*x) := by
    rw [sq, ← exp_add, ← add_mul]
    exact exp_two x ((abs_add_le _ _).trans (by linarith))
  have hw : |x| * exp (t*x) ≤ x^2 + (exp (s*x) + exp (-s*x)) := by
    have hn := sq_nonneg (|x| - exp (t*x))
    rw [sub_sq, sq_abs] at hn
    nlinarith [sq_nonneg x, sq_nonneg (exp (t*x))]
  have hh := mul_le_mul_of_nonneg_right ha (exp_pos (t*x)).le
  rw [mul_assoc] at hh
  linarith [mul_le_mul_of_nonneg_left hw (abs_nonneg t)]

theorem small_field (w x : X → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hv : ∑ i, w i * (x i)^2 ≤ 1) (ht : |t| ≤ s/2)
    (hp : value w x s ≤ D) (hm : value w x (-s) ≤ D) :
    value w x t ≤ value w x 0 + |t| * (1 + (D+D)) := by
  have hs := sum_le_sum (s := (univ : Finset X)) fun i _ =>
    mul_le_mul_of_nonneg_left (interpolate (x i) ht) (hw i)
  have hh := add_le_add hv (add_le_add hp hm)
  refine hs.trans ?_
  simp only [mul_add, mul_one, sum_add_distrib, value, zero_mul, exp_zero]
  simp only [value] at hh
  have he := mul_le_mul_of_nonneg_left hh (abs_nonneg t)
  simp only [mul_add, mul_sum, mul_one] at he
  simp_rw [mul_left_comm (w _) |t|]
  exact add_le_add le_rfl he

theorem moment_cut (k : ℕ) (hs : 0 < s) (hR : 0 < R) (x : ℝ) :
    x^2 ≤ R^2 + ((↑(k+2).factorial : ℝ) / s^(k+2) / R^k) *
      (exp (s*x) + exp (-s*x)) := by
  rcases le_total |x| R with hx|hx
  · exact (le_trans (le_of_eq (sq_abs x).symm) (pow_le_pow_left₀ (abs_nonneg x) hx 2)).trans
      (le_add_of_nonneg_right (by positivity))
  refine le_add_of_nonneg_of_le (sq_nonneg R) ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  have hf := pow_div_factorial_le_exp (s*|x|) (by positivity) (k+2)
  rw [div_le_iff₀ (by positivity)] at hf
  have ht : exp (s*|x|) ≤ exp (s*x) + exp (-s*x) := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (exp_pos _).le
    rw [abs_of_nonpos h, mul_neg, ← neg_mul]
    exact le_add_of_nonneg_left (exp_pos _).le
  calc
    _ ≤ x^2 * |x|^k * s^(k+2) := by gcongr
    _ = (s*|x|)^(k+2) := by rw [mul_pow, pow_add |x| k, sq_abs]; ring
    _ ≤ _ := (hf.trans (mul_le_mul_of_nonneg_right ht (by positivity))).trans_eq (mul_comm _ _)


theorem mean_cut (k : ℕ) (hs : 0 < s) (hR : 0 < R) (w x : X → ℝ) (hw : ∀ i, 0 ≤ w i)
    {U : ℝ} (hu : ∑ i, w i ≤ U) (hp : value w x s ≤ D * R^k)
    (hm : value w x (-s) ≤ D * R^k) :
    (∑ i, w i * (x i)^2) ≤ U * R^2 + ((↑(k+2).factorial : ℝ) / s^(k+2)) * (D+D) := by
  let B : ℝ := ↑(k+2).factorial / s^(k+2)
  refine (sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (moment_cut k hs hR (x i)) (hw i)).trans ?_
  simp only [mul_add, sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right hu (sq_nonneg R)
  change (∑ i, w i * (B / R^k * _)) + (∑ i, w i * (B / R^k * _)) ≤ _
  simp_rw [mul_left_comm (w _) (B / R^k), ← mul_sum, ← mul_add]
  refine (mul_le_mul_of_nonneg_left (add_le_add hp hm) (by unfold B; positivity :
      0 ≤ B / R^k)).trans ?_
  rw [← add_mul, ← mul_div_right_comm, ← mul_assoc, mul_div_cancel_right₀ _ (by positivity)]

theorem mean_power {U ε : ℝ} (hs : 0 < s) (hU : 0 < U) (hD : 0 < D) (hε : 0 < ε)
    (ζ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {I : Type*} [Fintype I] (w x : I → ℝ) (r : ℝ), 1 ≤ r →
      (∀ i, 0 ≤ w i) → (∑ i, w i) ≤ U → value w x s ≤ D * r^ζ →
      value w x (-s) ≤ D * r^ζ → (∑ i, w i * (x i)^2) ≤ C * r^ε := by
  obtain ⟨k,hk⟩ := exists_nat_ge (ζ / (ε/2))
  rw [div_le_iff₀ (by positivity),mul_comm] at hk
  let B : ℝ := ↑(k+2).factorial / s^(k+2) * (D+D)
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨U+B, by positivity, fun {I} _ w x r hr hw hu hp hm => ?_⟩
  have hr' : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have he : D * r^ζ ≤ D * (r^(ε/2))^k := by
    rw [← Real.rpow_mul_natCast hr'.le]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hr hk) hD.le
  have hc := mean_cut k hs (rpow_pos_of_pos hr' (ε/2)) w x hw hu (hp.trans he) (hm.trans he)
  rw [← Real.rpow_mul_natCast hr'.le, show ε/2*(↑(2:ℕ):ℝ) = ε by push_cast; ring] at hc
  rw [add_mul]
  exact hc.trans (add_le_add le_rfl (le_mul_of_one_le_right hb (one_le_rpow hr hε.le)))
end Quench.Heat.Laplace
end
