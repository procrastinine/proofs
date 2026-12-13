module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Choosing the length of an almost constant interval

At radius L, a cover by intervals of radius L⁻⁴ supplies a field value
with single-site mass at least 1/(1+2WL⁴). We choose L of order
log N / log log N so that the cost of imposing the same target on 2L
sites still permits more than N to the power 1−ε successful blocks.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.RarePattern

open Real Filter

/-- Half the number of sites in a trial. -/
def radius (ε : ℝ) (n : ℕ) : ℕ := ⌊ε/32 * log n / log (log n)⌋₊

/-- A uniform single-site lower bound from the cover. -/
def mass (W : ℝ) (l : ℕ) := 1 / (1 + 2*W*(l:ℝ)^4)

variable {ε W : ℝ}

lemma mass_pos (hW : 0 ≤ W) (l : ℕ) : 0 < mass W l := by unfold mass; positivity

lemma mass_le_one (hW : 0 ≤ W) (l : ℕ) : mass W l ≤ 1 :=
  div_le_self zero_le_one (le_add_of_nonneg_right (by positivity))

private theorem small_log {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ x in atTop, log x ≤ c * x^a := by
  filter_upwards [(isLittleO_log_rpow_atTop ha).bound hc, eventually_ge_atTop (1:ℝ)]
    with x hx hx'
  rwa [norm_of_nonneg (log_nonneg hx'),
    norm_of_nonneg (show 0 ≤ x^a from zero_le_one.trans (one_le_rpow hx' ha.le))] at hx

private theorem log_top : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- In particular log L grows at least as fast as half log log N. -/
theorem radius_bounds (hε : 0 < ε) (he : ε < 1) :
    ∀ᶠ n in atTop, 2 ≤ radius ε n ∧ √(log n) ≤ (radius ε n:ℝ) ∧
      (radius ε n:ℝ) ≤ log n ∧
      (radius ε n:ℝ) * log (log n) ≤ ε/32 * log n := by
  have hs := log_top.eventually (small_log (a := 1/2) (by norm_num)
    (show 0 < ε/64 by positivity))
  filter_upwards [hs,log_top.eventually (eventually_ge_atTop 4),
    (tendsto_log_atTop.comp log_top).eventually (eventually_ge_atTop 1)] with n hn hl ht
  change 1 ≤ log (log n) at ht
  have hp : 0 < log n := by linarith
  have hq : 0 < log (log n) := by linarith
  rw [← sqrt_eq_rpow] at hn
  have hr : 2 ≤ √(log n) := by nlinarith [sqrt_nonneg (log n),sq_sqrt hp.le]
  let x := ε/32 * log n / log (log n)
  have hx : 2 * √(log n) ≤ x := by
    unfold x
    rw [le_div_iff₀ hq]
    refine (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 2 * √(log n))).trans_eq ?_
    rw [show 2 * √(log n) * (ε/64 * √(log n)) = ε/32 * (√(log n))^2 by ring,
      sq_sqrt hp.le]
  have hlow : √(log n) ≤ (radius ε n:ℝ) := by
    change √(log n) ≤ (⌊x⌋₊:ℝ)
    linarith [Nat.lt_floor_add_one x]
  have hbound : (radius ε n:ℝ) ≤ x := Nat.floor_le (by linarith)
  have hu : (radius ε n:ℝ) * log (log n) ≤ ε/32 * log n := (le_div_iff₀ hq).mp hbound
  refine ⟨by exact_mod_cast hr.trans hlow, hlow, ?_, hu⟩
  exact (le_mul_of_one_le_right (by positivity) ht).trans
    (hu.trans (mul_le_of_le_one_left hp.le (by linarith)))

/-- The block probability loses less than the power ε/3 of N. -/
theorem block_mass (hW : 0 ≤ W) (hε : 0 < ε) (he : ε < 1) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-ε/3) ≤ (mass W (radius ε n))^(2*radius ε n) := by
  filter_upwards [radius_bounds hε he, log_top.eventually (eventually_ge_atTop 1),
    (tendsto_log_atTop.comp log_top).eventually (eventually_ge_atTop (log (1+2*W))),
    eventually_gt_atTop (0:ℕ)] with n hr hn hw hn'
  let l := radius ε n
  have hp : 0 < (n:ℝ) := by positivity
  have hl : 0 < log n := by linarith
  change log (1+2*W) ≤ log (log n) at hw
  have hc : 1+2*W*(l:ℝ)^4 ≤ (1+2*W) * (log n)^4 := by
    rw [add_mul, one_mul]
    exact add_le_add (one_le_pow₀ hn) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hr.2.2.1 4) (by positivity))
  have hu : log (1+2*W*(l:ℝ)^4) ≤ 5 * log (log n) := by
    refine (log_le_log (by positivity) hc).trans ?_
    rw [log_mul (by positivity) (by positivity),log_pow]
    norm_num
    linarith
  have hm : (l:ℝ) * log (log n) ≤ ε/32 * log n := hr.2.2.2
  rw [← log_le_log_iff (rpow_pos_of_pos hp _) (pow_pos (mass_pos hW _) _),
    log_rpow hp, log_pow, mass, log_div one_ne_zero (by positivity), log_one]
  push_cast
  change -ε/3 * log n ≤ 2*(l:ℝ)*(0-log (1+2*W*(l:ℝ)^4))
  linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg l), hm,mul_pos hε hl]

private theorem many_trials (hε : 0 < ε) (he : ε < 1) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1-ε/6) ≤ (↑(n/(4*radius ε n)) : ℝ) := by
  have hs := tendsto_natCast_atTop_atTop.eventually
    (small_log (a := ε/6) (by positivity) (show (0:ℝ) < 1/8 by norm_num))
  filter_upwards [radius_bounds hε he,hs,eventually_ge_atTop 1] with n hr hn hn'
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn'
  have hl := hr.1
  have ha := hr.2.2.1.trans hn
  let x := (n:ℝ)^(1-ε/6)
  have hx : 1 ≤ x := one_le_rpow hp (by linarith)
  refine (Nat.le_ceil x).trans (Nat.cast_le.mpr ((Nat.le_div_iff_mul_le (by omega)).mpr ?_))
  have hb : (⌈x⌉₊:ℝ) ≤ 2*x := by linarith [Nat.ceil_lt_add_one (zero_le_one.trans hx)]
  have hu : (⌈x⌉₊:ℝ) * (4*(radius ε n:ℝ)) ≤ (n:ℝ) := by
    refine (mul_le_mul hb (mul_le_mul_of_nonneg_left ha (show (0:ℝ) ≤ 4 by norm_num))
      (by positivity) (by unfold x; positivity)).trans_eq ?_
    rw [show 2*x*(4*(1/8*(n:ℝ)^(ε/6))) = x*(n:ℝ)^(ε/6) by ring]
    unfold x
    rw [← rpow_add (by linarith : 0 < (n:ℝ)),sub_add_cancel,rpow_one]
  exact_mod_cast hu

/-- Lower bound on the expected number of successes. -/
def expected (W : ℝ) (n l : ℕ) := (↑(n/(4*l)) : ℝ) * mass W l ^ (2*l)

/-- The product is large enough for a stretched exponential bound on
the failure probability in each box. -/
theorem expected_lower (hW : 0 ≤ W) (hε : 0 < ε) (he : ε < 1) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1-ε/2) ≤ expected W n (radius ε n) := by
  filter_upwards [many_trials hε he,block_mass hW hε he,eventually_gt_atTop 0]
    with n ht hb hn
  rw [show 1-ε/2 = 1-ε/6 + -ε/3 by ring,rpow_add (by positivity : 0 < (n:ℝ))]
  exact mul_le_mul ht hb (by positivity) (by positivity)

/-- Enough disjoint blocks fit in the middle half even after payment
of the logarithmic term for all locations, sizes and eligible radii. -/
theorem enough_trials (hW : 0 ≤ W) (hε : 0 < ε) (he : ε < 1) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^(1-ε) + 4*log n ≤ expected W n (radius ε n) / 4 := by
  have hs := tendsto_natCast_atTop_atTop.eventually
    (small_log (a := 1-ε) (by linarith) (show (0:ℝ) < 1 by norm_num))
  have hu := ((tendsto_rpow_atTop (show 0 < ε/2 by positivity)).comp
    tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 20)
  filter_upwards [expected_lower hW hε he,hs,hu,eventually_gt_atTop 0]
    with n ht hl ha hn
  have hp : 0 < (n:ℝ) := by positivity
  change 20 ≤ (n:ℝ)^(ε/2) at ha
  refine le_trans ?_ (div_le_div_of_nonneg_right ht (by norm_num))
  rw [show 1-ε/2 = 1-ε + ε/2 by ring,rpow_add hp]
  linarith only [hl,mul_le_mul_of_nonneg_left ha (rpow_pos_of_pos hp (1-ε)).le]

end Mbl.Counting.RarePattern
