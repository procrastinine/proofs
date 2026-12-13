module

public import Quench.Response.Neutral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# A spacelike Fourier test for the energy two-point function

Center each spacelike coordinate at π and divide it by two. In the
new coordinate x an endpoint weight of exponent d is cos(x)^(d-1).
An integration by parts identifies the two frequencies of every
integer mode. The corresponding positive frequency vanishes on
the entire tower starting at 2/5.
-/

@[expose] public section
noncomputable section
open Real Filter Topology intervalIntegral Finset MeasureTheory

namespace Quench.Neutral

def W (d x : ℝ) := cos x ^ (d - 1)
def moment (d a : ℝ) := ∫ x in -(π/2)..π/2, W d x * cos (a*x)
def freq (d : ℝ) := d + 1 / 5

variable {d : ℝ}

theorem W_cont (hd : 1 < d) : Continuous (W d) :=
  (continuous_rpow_const (sub_nonneg.mpr hd.le)).comp continuous_cos

theorem W_int (hd : 1 < d) (a : ℝ) :
    IntervalIntegrable (fun x => W d x * cos (a*x)) volume (-(π/2)) (π/2) :=
  ((W_cont hd).mul (continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _

theorem ibp (hd : 1 < d) (a : ℝ) :
    (a+d) * moment d (a+1) + (a-d) * moment d (a-1) = 0 := by
  let f (x : ℝ) := 2 * (cos x ^ d * sin (a*x))
  let u (x : ℝ) := (a+d) * (W d x * cos ((a+1)*x))
  let v (x : ℝ) := (a-d) * (W d x * cos ((a-1)*x))
  have hu : IntervalIntegrable u volume (-(π/2)) (π/2) := (W_int hd _).const_mul _
  have hv : IntervalIntegrable v volume (-(π/2)) (π/2) := (W_int hd _).const_mul _
  have hder (x : ℝ) (_ : x ∈ Set.uIcc (-(π/2)) (π/2)) :
      HasDerivAt f ((u + v) x) x := by
    have hpow : cos x ^ d = cos x ^ (d-1) * cos x := by
      by_cases h : cos x = 0
      · rw [h, zero_rpow (by linarith : d ≠ 0), mul_zero]
      · simpa only [sub_add_cancel] using rpow_add_one h (d-1)
    have h := (((Real.hasDerivAt_cos x).rpow_const (Or.inr hd.le)).mul
      (((hasDerivAt_id' x).const_mul a).sin)).const_mul (2:ℝ)
    convert h using 1
    dsimp only [Pi.add_apply, u, v, W]
    rw [add_mul a 1 x, sub_mul a 1 x, one_mul, Real.cos_add, Real.cos_sub, hpow]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hu.add hv)
  simp only [Pi.add_apply] at h
  rw [intervalIntegral.integral_add hu hv] at h
  unfold u v at h
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  have hd0 : d ≠ 0 := by linarith
  simpa only [moment, f, cos_neg, cos_pi_div_two, zero_rpow hd0, zero_mul, mul_zero,
    sub_zero] using h

theorem constant_pos (hd : 1 < d) : 0 < moment d 0 := by
  apply intervalIntegral.integral_pos (by linarith [Real.pi_pos])
  · simp only [zero_mul, cos_zero, mul_one]
    exact (W_cont hd).continuousOn
  · intro x hx
    simp only [zero_mul, cos_zero, mul_one]
    exact Real.rpow_nonneg (cos_nonneg_of_mem_Icc ⟨hx.1.le, hx.2⟩) _
  · exact ⟨0, ⟨by linarith [pi_pos], by linarith [pi_pos]⟩, by simp [W]⟩

theorem base_pos (hd : 1 < d) (hd' : d ≤ high) :
    0 < moment d (freq d) := by
  have h := ibp hd 1
  rw [sub_self, show (1:ℝ) + 1 = 2 by norm_num] at h
  have h2 : 0 < moment d 2 := by
    by_contra! hc
    have hneg := mul_neg_of_neg_of_pos (sub_neg.mpr hd) (constant_pos hd)
    linarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ 1+d) hc]
  refine h2.trans_le (integral_mono_on (by linarith [pi_pos]) (W_int hd _) (W_int hd _) ?_)
  intro x hx
  refine mul_le_mul_of_nonneg_left ?_ (rpow_nonneg (cos_nonneg_of_mem_Icc hx) _)
  rw [← cos_abs (2*x), ← cos_abs (freq d * x)]
  have hf : 0 ≤ freq d := by unfold freq; linarith
  have hf' : freq d ≤ 2 := by unfold freq; unfold high at hd'; linarith
  apply cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
  · rw [abs_le]; constructor <;> linarith [hx.1, hx.2]
  · rw [abs_mul, abs_mul, abs_of_nonneg hf, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact mul_le_mul_of_nonneg_right hf' (abs_nonneg _)

theorem shift_moment (hd : 1 < d) (k : ℝ) :
    (k+3/5+d) * moment d (freq d + 2*(k+1)) +
      (k+3/5) * moment d (freq d + 2*k) = 0 := by
  have h := ibp hd (freq d + 2*k+1)
  rw [show freq d + 2*k + 1 + 1 = freq d + 2*(k+1) by ring, add_sub_cancel_right] at h
  unfold freq at *
  linarith

theorem shifted_zero (hd : 1 < d) (m : ℕ) :
    moment d (freq d + 2 * (m + 2/5)) = 0 := by
  induction m with
  | zero =>
    have h := shift_moment hd (-(3/5))
    norm_num at h ⊢
    exact h.resolve_left (by linarith)
  | succ m ih =>
    have h := shift_moment hd (m+2/5)
    rw [ih, mul_zero, add_zero] at h
    rw [Nat.cast_succ, show (m:ℝ)+1+2/5 = m+2/5+1 by ring]
    exact (mul_eq_zero.mp h).resolve_left (by linarith [(Nat.cast_nonneg (α := ℝ) m)])

theorem integer_plus (hd : 1 < d) (m : ℕ) :
    moment d (freq d + 2 * m) = (-1)^m * moment d (freq d) * pos d m := by
  induction m with
  | zero => simp [pos]
  | succ m ih =>
    have h := shift_moment hd m
    rw [ih] at h
    rw [Nat.cast_succ, pos, pow_succ, ← mul_div_assoc]
    have hpos : 0 < (m:ℝ) + 3/5 + d := by linarith [Nat.cast_nonneg (α := ℝ) m]
    apply (eq_div_iff hpos.ne').mpr
    linarith

theorem integer_minus (hd : 1 < d) (m : ℕ) :
    moment d (freq d - 2 * m) =
      (-1)^m * moment d (freq d) * (pos d m * ratio d m) := by
  induction m with
  | zero => simp [pos, ratio]
  | succ m ih =>
    have h := shift_moment hd (-(m:ℝ) - 1)
    rw [show freq d + 2 * (-(m:ℝ) - 1 + 1) = freq d - 2*m by ring, ih,
      show freq d + 2 * (-(m:ℝ) - 1) = freq d - 2*((m:ℝ)+1) by ring] at h
    rw [Nat.cast_succ, ratio_neg _ _ (by linarith), pow_succ, ← mul_div_assoc]
    apply (eq_div_iff (by positivity : (m:ℝ) + 2/5 ≠ 0)).mpr
    linarith

/-- Each chiral frequency has an integer part and an offset. The
factor below is twice the integral of a single sine wave against
the test on the spacelike square, with the endpoint coordinates
centered and divided by two. -/
def pairing (a : ℝ) (m n : ℕ) : ℝ :=
  (-1 : ℝ)^(m+n) *
  (moment high (freq high - 2*(m+a)) * moment low (freq low + 2*(n+a)) -
   moment high (freq high + 2*(m+a)) * moment low (freq low - 2*(n+a)))

theorem pairing_shifted (m n : ℕ) : pairing (2/5) m n = 0 := by
  unfold pairing
  rw [shifted_zero (d := high) (by norm_num [high]),
    shifted_zero (d := low) (by norm_num [low]), mul_zero, zero_mul, sub_zero, mul_zero]

def factor := moment high (freq high) * moment low (freq low)

theorem factor_pos : 0 < factor := mul_pos
  (base_pos (by norm_num [high]) le_rfl)
  (base_pos (by norm_num [low]) (by norm_num [high, low]))

theorem pairing_integer (m n : ℕ) :
    pairing 0 m n = factor * defect m n := by
  have hh : 1 < high := by norm_num [high]
  have hl : 1 < low := by norm_num [low]
  unfold pairing factor defect
  rw [add_zero, add_zero, integer_minus hh, integer_plus hl, integer_plus hh, integer_minus hl]
  calc
    _ = ((-1 : ℝ)^(m+n))^2 *
        (moment high (freq high) * moment low (freq low) *
          (pos high m * pos low n * (ratio high m - ratio low n))) := by rw [pow_add]; ring
    _ = _ := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num

/-- Testing a finite Fourier truncation against a fixed weight. -/
def observed (C₀ C₁ : ℕ → ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ m ∈ range k, ∑ n ∈ range k, (C₀ m n * pairing 0 m n + C₁ m n * pairing (2/5) m n)

theorem observed_eq (C₀ C₁ : ℕ → ℕ → ℝ) (k : ℕ) :
    observed C₀ C₁ k = factor * cut C₀ k := by
  simp only [observed, cut, term, pairing_shifted, pairing_integer, mul_zero, add_zero, mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

theorem exclude_of_test {C₀ C₁ : ℕ → ℕ → ℝ} (hc : ∀ m n, 0 ≤ C₀ m n)
    (hs : ∀ m n, C₀ m n = C₀ n m) (hole : ∀ n, C₀ 1 n = 0)
    (h : Tendsto (observed C₀ C₁) atTop (𝓝 0))
    (m n : ℕ) (hne : m ≠ 0 ∨ n ≠ 0) : C₀ m n = 0 := by
  apply exclude hc hs hole _ m n hne
  have h' := h.div_const factor
  rw [zero_div] at h'
  apply Tendsto.congr' _ h'
  exact Eventually.of_forall fun k => by
    simp only [observed_eq, mul_div_cancel_left₀ _ factor_pos.ne']

end Quench.Neutral
