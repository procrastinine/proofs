module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# A quantitative multiscale estimate for transfer probabilities

Suppose a nonincreasing function contracts by a fixed factor when time
is multiplied by a large scale d to a fixed power k, up to an additive
error C/d. On the nth time scale use d = exp n for all n iterations.
Both the accumulated error and the remaining initial term then decay
exponentially in n, while log time grows quadratically.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.ScaleDecay

open Real

section

variable {b : ℝ → ℝ} {q C d T : ℝ} {k : ℕ}
    (hq : 0 ≤ q) (h₁q : q < 1) (hC : 0 ≤ C) (h₁ : b 1 ≤ 1)
    (hs : ∀ d u : ℝ, 2 ≤ d → 1 ≤ u → b (d^k * u) ≤ q*b u + C/d)

include hq h₁q hC h₁ hs

/-- The accumulated error is bounded by the fixed point of the
one-step affine contraction with d held constant. -/
theorem iterate (hd : 2 ≤ d) (n : ℕ) :
    b ((d^k)^n) ≤ exp (-(1-q)*n) + C/(1-q)/d := by
  have hd' : 1 ≤ d := by linarith
  have hd₀ : 0 < d := by linarith
  have hκ : 0 < 1-q := sub_pos.mpr h₁q
  induction n with
  | zero =>
    rw [pow_zero, Nat.cast_zero, mul_zero, exp_zero]
    exact h₁.trans (le_add_of_nonneg_right (by positivity))
  | succ n ih =>
    have he : q ≤ exp (-(1-q)) := by linarith [add_one_le_exp (-(1-q))]
    have hi : q * (C/(1-q)/d) + C/d = C/(1-q)/d := by
      field_simp
      ring
    rw [pow_succ', Nat.cast_succ, mul_add, mul_one, exp_add, mul_comm (exp _)]
    refine (hs d _ hd (one_le_pow₀ (one_le_pow₀ hd'))).trans ?_
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left ih hq) le_rfl) ?_
    rw [mul_add, add_assoc, hi]
    exact add_le_add (mul_le_mul_of_nonneg_right he (exp_pos _).le) le_rfl

/-- The discrete scales used to interpolate between observation times. -/
theorem grid (n : ℕ) :
    b (exp ((k:ℝ)*n^2)) ≤ (1+C/(1-q)) * exp (-(1-q)*n) := by
  have hκ : 0 < 1-q := sub_pos.mpr h₁q
  by_cases hn : n = 0
  · rw [hn, Nat.cast_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, exp_zero,
      mul_zero, exp_zero, mul_one]
    exact h₁.trans (le_add_of_nonneg_right (by positivity))
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hd : 2 ≤ exp n := by linarith [add_one_le_exp (n:ℝ)]
  have he : exp ((k:ℝ)*n^2) = ((exp n)^k)^n := by
    rw [← exp_nat_mul, ← exp_nat_mul]
    congr 1
    ring
  rw [he, add_mul, one_mul]
  refine (iterate hq h₁q hC h₁ hs hd n).trans (add_le_add le_rfl ?_)
  rw [div_eq_mul_inv (C/(1-q)), ← exp_neg]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) (by positivity)

variable (hm : AntitoneOn b (Set.Ici 1))

include hm

/-- An explicit estimate for every positive integer scale exponent k.
Only the initial value, monotonicity and the recursion are needed. -/
theorem bound (hk : 0 < k) (hT : 1 ≤ T) :
    b T ≤ ((1+C/(1-q)) * exp (1-q)) * exp (-((1-q)/√k) * √(log T)) := by
  have hκ : 0 < 1-q := sub_pos.mpr h₁q
  have ht : 0 ≤ log T := log_nonneg hT
  have hk' : 0 < (k:ℝ) := by positivity
  let n := ⌊√(log T) / √k⌋₊
  have hn : (n:ℝ)*√k ≤ √(log T) :=
    (le_div_iff₀ (by positivity : 0 < √k)).mp (Nat.floor_le (by positivity))
  have hh : exp ((k:ℝ)*n^2) ≤ T := by
    rw [← le_log_iff_exp_le (by linarith)]
    have h := pow_le_pow_left₀ (by positivity) hn 2
    rw [mul_pow, sq_sqrt hk'.le, sq_sqrt ht] at h
    rwa [mul_comm]
  have hl : 1 ≤ exp ((k:ℝ)*n^2) := one_le_exp (by positivity)
  refine (hm hl hT hh).trans ((grid hq h₁q hC h₁ hs n).trans ?_)
  rw [mul_assoc, ← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
  have h : √(log T)/√k < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have he : -((1-q)/√k) * √(log T) = -(1-q) * (√(log T)/√k) := by ring
  rw [he]
  nlinarith

end

/-- The power five used in the energy-transfer comparison. -/
theorem decay {b : ℝ → ℝ} {q C : ℝ}
    (hq : 0 ≤ q) (h₁q : q < 1) (hC : 0 ≤ C) (h₁ : b 1 ≤ 1)
    (hs : ∀ d u : ℝ, 2 ≤ d → 1 ≤ u → b (d^5 * u) ≤ q*b u + C/d)
    (hm : AntitoneOn b (Set.Ici 1)) :
    ∃ c : ℝ, 0 < c ∧ ∃ D : ℝ, 0 < D ∧
      ∀ T : ℝ, 2 ≤ T → b T ≤ D * exp (-c * √(log T)) := by
  have hκ : 0 < 1-q := sub_pos.mpr h₁q
  refine ⟨(1-q)/√(5:ℝ), by positivity, (1+C/(1-q))*exp (1-q), by positivity, ?_⟩
  intro T hT
  simpa only [Nat.cast_ofNat] using bound hq h₁q hC h₁ hs hm (by decide) (by linarith : 1 ≤ T)

/-- Exponential rate after evaluating the contraction at square-root time. -/
def rate (q : ℝ) (k : ℕ) := (1-q)/√k/√2

/-- The second term absorbs the finite-time remainder 4/T. -/
def prefactor (q C : ℝ) (k : ℕ) :=
  (1+C/(1-q))*exp (1-q) + 4*exp ((rate q k)^2/4)

variable {b p : ℝ → ℝ} {q C T B η W : ℝ} {k : ℕ}

theorem rate_pos (hq : q < 1) (hk : 0 < k) : 0 < rate q k := by
  have hκ := sub_pos.mpr hq
  unfold rate
  positivity

theorem prefactor_pos (hq : q < 1) (hC : 0 ≤ C) (k : ℕ) : 0 < prefactor q C k := by
  have hκ := sub_pos.mpr hq
  unfold prefactor
  positivity

/-- Optimization over the interval radius costs a factor of four in
the exponent. The transfer estimate is needed at just one radius. -/
theorem mean_of_transfer {A z : ℝ} (ha : 0 ≤ A) (hz : 0 ≤ z)
    (ht : p (2*exp z) ≤ (1+(2*exp z)^2) * (A * exp (-(4*z))))
    (hw : ∀ r : ℝ, 0 < r → W ≤ √(2*p (2*r)) + η*T/4 + 2*(1+B)/r) :
    W ≤ (√(10*A) + 2*(1+B)) * exp (-z) + η*T/4 := by
  have hr : 1 ≤ exp z := one_le_exp hz
  have hc : 1+(2*exp z)^2 ≤ 5*(exp z)^2 := by nlinarith
  have he : 2*p (2*exp z) ≤ (10*A) * (exp (-z))^2 := by
    refine (mul_le_mul_of_nonneg_left
      (ht.trans (mul_le_mul_of_nonneg_right hc (by positivity))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
    have hd : exp (-(4*z)) = (exp z)⁻¹^4 := by
      rw [exp_neg, show (4:ℝ)*z = (↑(4:ℕ):ℝ)*z by norm_num, exp_nat_mul, inv_pow]
    rw [hd, exp_neg]
    have hp : 0 < exp z := exp_pos _
    field_simp
    ring
  have hu := sqrt_le_sqrt he
  rw [sqrt_mul (by positivity : 0 ≤ 10*A), sqrt_sq (exp_pos _).le] at hu
  refine (hw _ (exp_pos z)).trans ((add_le_add (add_le_add hu le_rfl) le_rfl).trans_eq ?_)
  rw [exp_neg]
  ring

section

variable (hq : 0 ≤ q) (h₁q : q < 1) (hC : 0 ≤ C) (h₁ : b 1 ≤ 1)
    (hs : ∀ d u : ℝ, 2 ≤ d → 1 ≤ u → b (d^k * u) ≤ q*b u + C/d)
    (hm : AntitoneOn b (Set.Ici 1)) (hk : 0 < k) (hT : 1 ≤ T)

include hq h₁q hC h₁ hs hm hk hT

/-- Combining the square-root observation time with the finite-time
remainder preserves decay exponential in the square root of log time. -/
theorem comparison :
    b (√T) + 4/T ≤ prefactor q C k * exp (-(rate q k) * √(log T)) := by
  have ht : 0 < T := zero_lt_one.trans_le hT
  have hl : 0 ≤ log T := log_nonneg hT
  have h := bound hq h₁q hC h₁ hs hm hk
    (show 1 ≤ √T by simpa only [sqrt_one] using sqrt_le_sqrt hT)
  have he : -((1-q)/√k)*√(log (√T)) = -(rate q k) * √(log T) := by
    rw [log_sqrt ht.le, sqrt_div hl, rate]
    ring
  rw [he] at h
  rw [prefactor, add_mul]
  refine add_le_add h ?_
  rw [mul_assoc, ← exp_add, div_eq_mul_inv, ← exp_log ht, log_exp, ← exp_neg]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)
  linarith only [sq_sqrt hl, sq_nonneg (√(log T) - rate q k/2)]

/-- Quantitative mean Schmidt-weight bound. The variable η can be a
mean residual rather than a uniform bound on all the vectors. -/
theorem mean (ht : ∀ R : ℝ, 1 ≤ R → p R ≤ (1+R^2) * (b (√T) + 4/T))
    (hw : ∀ r : ℝ, 0 < r → W ≤ √(2*p (2*r)) + η*T/4 + 2*(1+B)/r) :
    W ≤ (√(10*prefactor q C k) + 2*(1+B)) *
      exp (-(rate q k/4) * √(log T)) + η*T/4 := by
  let z := rate q k/4 * √(log T)
  have hz : 0 ≤ z := mul_nonneg (by have := rate_pos h₁q hk; positivity) (sqrt_nonneg _)
  rw [neg_mul]
  refine mean_of_transfer (prefactor_pos h₁q hC k).le hz ?_ hw
  refine (ht _ (by linarith [one_le_exp hz])).trans ?_
  rw [show -(4*z) = -(rate q k) * √(log T) by unfold z; ring]
  exact mul_le_mul_of_nonneg_left (comparison hq h₁q hC h₁ hs hm hk hT) (by positivity)

end

end Mbl.Counting.ScaleDecay
