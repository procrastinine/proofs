module

public import Kpz.Profile.WaveUniformPrices

/-!
# Error budgets for the two spectral windows

The smaller range of spatial coordinates permits continuation over a shorter
distance in the spectral disk. This distinction matters when estimating the
finite-colour error at the lower dimension threshold.
-/

@[expose] public section

noncomputable section

open Real Set

namespace Kpz.Profile.UniformColour.Certificate.Square

/-- The first comparison uses only displacements up to 1.8. The second
uses the entire interval from zero to five. -/
inductive Window
  | near
  | far

def Window.available : Window → ℝ → ℝ → Prop
  | .near, _, x => x ≤ 1.8
  | .far, d, _ => Wide d

def Window.cost : Window → ℝ
  | .near => 0.0001
  | .far => 0.02

def Window.digits : Window → ℕ
  | .near => 31
  | .far => 66

def Window.exponent : Window → ℝ
  | .near => 0.30
  | .far => 0.485

def Window.radius : Window → ℝ
  | .near => 2
  | .far => 3.2

def Window.depth : Window → ℝ
  | .near => 0.24
  | .far => 0.4

/-- Bounds on the kernel difference on a real square and on the bidisk. -/
def minor (L : ℝ) : ℝ := 10^80 * (log L)^6 / L^5
def major (w : Window) (L : ℝ) : ℝ := 10^w.digits * L

/-- A factor two on the semicircle allows an analytic factor vanishing at
the two corners of the half disk. -/
def envelope (w : Window) (L : ℝ) : ℝ :=
  exp ((1-w.exponent)*log (minor L) + w.exponent * log (2*major w L))

variable {d n u x L : ℝ} {w : Window}

lemma log_length (hd : Large d) : log (length d) = (1/9) * log d := by
  rw [length, Real.log_rpow hd.positive]

lemma log_length_lower (hd : Large d) : 575/9 ≤ log (length d) := by
  rw [log_length hd]
  linarith only [hd.log_bound]

lemma length_lower (hd : Large d) : 10^27 ≤ length d :=
  hd.power 27 (a := 1/9) (by norm_num) (by norm_num)

lemma minor_pos (h : 1 < L) : 0 < minor L := by
  have hl : 0 < L := zero_lt_one.trans h
  have ht := Real.log_pos h
  unfold minor
  positivity

lemma major_pos (w : Window) (h : 0 < L) : 0 < major w L := by
  unfold major
  positivity

lemma envelope_pos (w : Window) (L : ℝ) : 0 < envelope w L :=
  Real.exp_pos _

lemma log_minor (h : 1 < L) :
    log (minor L) = 80 * log 10 + 6 * log (log L) - 5 * log L := by
  have ht := Real.log_pos h
  have hl : 0 < L := zero_lt_one.trans h
  rw [minor, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  norm_num

lemma log_major (w : Window) (h : 0 < L) :
    log (2 * major w L) = log 2 + w.digits * log 10 + log L := by
  rw [major, ← mul_assoc, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow]

private lemma log_log_bound (h : 1 < L) :
    log (log L) ≤ 2 * log 10 + log L / 100 - 1 := by
  have ht := Real.log_pos h
  have hs := Real.log_le_sub_one_of_pos (show 0 < log L / 10^2 by positivity)
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow] at hs
  norm_num at hs
  linarith only [hs]

lemma log_order (w : Window) (hd : Large d) :
    log (minor (length d)) ≤ log (2*major w (length d)) := by
  have hl : 1 < length d := lt_of_lt_of_le (by norm_num) (length_lower hd)
  rw [log_minor hl,log_major w (zero_lt_one.trans hl)]
  have ha := log_length_lower hd
  have hb := log_log_bound hl
  have hc : 0 ≤ (w.digits:ℝ) * log 10 := mul_nonneg (Nat.cast_nonneg _)
    (Real.log_nonneg (by norm_num))
  linarith only [ha,hb,hc,log_ten_upper,Real.log_two_gt_d9]

private lemma log_small :
    -5 * log 10 ≤ log (0.95 * Window.near.cost) := by
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 1 / 10^5)
    (show (1:ℝ) / 10^5 ≤ 0.95 * Window.near.cost by norm_num [Window.cost])
  rw [Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_pow] at h
  norm_num at h
  linarith only [h]

private lemma log_wide :
    0.473 - 2 * log 10 ≤ log (0.95 * Window.far.cost) := by
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 1.9)
  rw [show 0.95 * Window.far.cost = 1.9 / 10^2 by norm_num [Window.cost],
    Real.log_div (by positivity) (by positivity), Real.log_pow]
  norm_num at h ⊢
  linarith only [h]

/-- The interpolated bound includes the Cauchy differentiation factor.
A twentieth of the budget is left for the change of normalization. -/
theorem price (hd : Large d) (hw : w.available d x) :
    10^4 * envelope w (length d) ≤ 0.95 * Price.lengthError d w.cost := by
  have hl : 1 < length d := lt_of_lt_of_le (by norm_num) (length_lower hd)
  have hc : 0 < w.cost := by cases w <;> norm_num [Window.cost]
  have hd₀ := hd.positive
  have he := envelope_pos w (length d)
  rw [Price.lengthError, ← mul_assoc (0.95:ℝ),
    ← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (by positivity) (by positivity), Real.log_rpow hd₀,
    envelope, Real.log_exp, log_minor hl, log_major w (zero_lt_one.trans hl)]
  have hb := log_log_bound hl
  have ht := log_length hd
  cases w with
  | near =>
    norm_num [Window.exponent, Window.digits]
    linarith only [hb, ht, hd.log_bound, log_small, log_ten_upper, Real.log_two_lt_d9]
  | far =>
    have hf : Wide d := hw
    have hheight := hf.height
    norm_num [Window.exponent, Window.digits] at hheight ⊢
    linarith only [hb, ht, hheight, log_wide, log_ten_lower, log_ten_upper,
      Real.log_two_lt_d9]

private lemma scalar_budget (w : Window) (hd : Large d) :
    4 / d ≤ 0.05 * w.cost := by
  apply (div_le_iff₀ hd.positive).mpr
  have hk := hd.power 7 (a := 1) (by norm_num) (by norm_num)
  rw [Real.rpow_one] at hk
  cases w <;> norm_num [Window.cost] <;> linarith only [hk]

theorem normalization (w : Window) (hd : Large d) (hn : d ≤ n) (hu : longStep d ≤ u) :
    4 / u / n^2 ≤ 0.05 * Price.lengthError d w.cost := by
  have hd₀ := hd.positive
  have hu₀ := hd.shift_range.1
  have hn₀ := hd₀.trans_le hn
  calc
    _ ≤ 4 / longStep d / d^2 := by gcongr
    _ = 4 * d^(-(1/54:ℝ)) * d^(-(35/18:ℝ)) := by
      rw [longStep, Real.rpow_neg hd₀.le, div_inv_eq_mul, mul_div_assoc,
        show d^2 = d^(2:ℝ) by norm_cast, ← Real.rpow_sub hd₀,
        mul_assoc (4:ℝ) (d^(-(1/54:ℝ))), ← Real.rpow_add hd₀]
      norm_num
    _ ≤ 4 * d^(-(1/54:ℝ)) * d^(-(1:ℝ)) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Real.rpow_le_rpow_of_exponent_le hd.one (by norm_num)
    _ = 4 / d * d^(-(1/54:ℝ)) := by
      rw [Real.rpow_neg_one]
      ring
    _ ≤ _ := by
      rw [Price.lengthError, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (scalar_budget w hd) (by positivity)

end Kpz.Profile.UniformColour.Certificate.Square
