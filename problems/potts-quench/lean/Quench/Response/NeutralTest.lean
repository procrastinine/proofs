module

public import Quench.Response.NeutralFourier

/-!
# One test of spacelike locality

No growth condition is needed when this scalar integral is available.
It involves both chiral families and only the imaginary part of the
correlation on the open spacelike square.
-/

@[expose] public section
noncomputable section
open Real Filter Topology Finset MeasureTheory

namespace Quench.Neutral

theorem sine_moment (d a : ℝ) :
    (∫ x in -(π/2)..π/2, W d x * sin (a*x)) = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := -(π/2)) (b := π/2)
    (fun x => W d x * sin (a*x))
  simp only [W, neg_neg, cos_neg, mul_neg, sin_neg, intervalIntegral.integral_neg] at h
  unfold W
  linarith

theorem cos_shift (d a t : ℝ) (hd : 1 < d) :
    (∫ x in -(π/2)..π/2, W d x * cos (t+a*x)) = cos t * moment d a := by
  have hi : IntervalIntegrable (fun x => W d x * sin (a*x)) volume (-(π/2)) (π/2) :=
    ((W_cont hd).mul (continuous_sin.comp
      (continuous_const.mul continuous_id))).intervalIntegrable _ _
  simp_rw [cos_add, mul_sub, mul_left_comm (W d _) (cos t), mul_left_comm (W d _) (sin t)]
  rw [intervalIntegral.integral_sub ((W_int hd a).const_mul _) (hi.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, sine_moment,
    mul_zero, sub_zero, moment]

def probe (x y : ℝ) : ℝ :=
  2 * sin (freq high * x + freq low * y) * W high x * W low y

def wave (a : ℝ) (m n : ℕ) (x y : ℝ) : ℝ :=
  (-1:ℝ)^(m+n) * sin (2 * (m+a) * x - 2 * (n+a) * y)

def slice (a : ℝ) (m n : ℕ) (x : ℝ) : ℝ :=
  (-1:ℝ)^(m+n) * (
    W high x * cos ((freq high - 2*(m+a))*x) * moment low (freq low + 2*(n+a)) -
    W high x * cos ((freq high + 2*(m+a))*x) * moment low (freq low - 2*(n+a)))

theorem inner_wave (a : ℝ) (m n : ℕ) (x : ℝ) :
    (∫ y in -(π/2)..π/2, probe x y * wave a m n x y) = slice a m n x := by
  have hd : 1 < low := by norm_num [low]
  let u := freq high * x + 2 * (m+a) * x
  let v := freq high * x - 2 * (m+a) * x
  let I : ℝ → ℝ := fun y => W low y * cos (v + (freq low + 2*(n+a))*y)
  let J : ℝ → ℝ := fun y => W low y * cos (u + (freq low - 2*(n+a))*y)
  have hI : Continuous I := by have := W_cont hd; unfold I; fun_prop
  have hJ : Continuous J := by have := W_cont hd; unfold J; fun_prop
  have h (y : ℝ) : probe x y * wave a m n x y =
      ((-1:ℝ)^(m+n) * W high x) * (I y - J y) := by
    have z := two_mul_sin_mul_sin (freq high * x + freq low * y)
      (2 * (m+a) * x - 2 * (n+a) * y)
    rw [show freq high * x + freq low * y - (2 * (m+a) * x - 2 * (n+a) * y)
      = v + (freq low + 2 * (n+a))*y by unfold v; ring,
      show freq high * x + freq low * y + (2 * (m+a) * x - 2 * (n+a) * y)
      = u + (freq low - 2 * (n+a))*y by unfold u; ring] at z
    unfold probe wave I J
    linear_combination (-1:ℝ)^(m+n) * W high x * W low y * z
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
    (hI.intervalIntegrable _ _) (hJ.intervalIntegrable _ _)]
  unfold I J
  rw [cos_shift _ _ _ hd, cos_shift _ _ _ hd]
  unfold slice u v
  rw [add_mul (freq high), sub_mul (freq high)]
  ring

theorem slice_cont (a : ℝ) (m n : ℕ) : Continuous (slice a m n) := by
  have hw := W_cont (show 1 < high by norm_num [high])
  unfold slice
  fun_prop

theorem outer_wave (a : ℝ) (m n : ℕ) :
    (∫ x in -(π/2)..π/2, slice a m n x) = pairing a m n := by
  have hd : 1 < high := by norm_num [high]
  unfold slice
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      ((W_int hd _).mul_const _) ((W_int hd _).mul_const _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  rfl


def signal (C₀ C₁ : ℕ → ℕ → ℝ) (k : ℕ) (x y : ℝ) : ℝ :=
  ∑ m ∈ range k, ∑ n ∈ range k,
    (C₀ m n * wave 0 m n x y + C₁ m n * wave (2/5) m n x y)

def test (C₀ C₁ : ℕ → ℕ → ℝ) (k : ℕ) :=
  ∫ x in -(π/2)..π/2, ∫ y in -(π/2)..π/2, probe x y * signal C₀ C₁ k x y

private theorem integrate_cut {k : ℕ} {u v : ℕ → ℕ → ℝ → ℝ}
    {C₀ C₁ : ℕ → ℕ → ℝ}
    (hu : ∀ i j, Continuous (u i j)) (hv : ∀ i j, Continuous (v i j)) :
    (∫ x in -(π/2)..π/2, ∑ i ∈ range k, ∑ j ∈ range k,
      (C₀ i j * u i j x + C₁ i j * v i j x)) =
    ∑ i ∈ range k, ∑ j ∈ range k,
      (C₀ i j * (∫ x in -(π/2)..π/2, u i j x) + C₁ i j * (∫ x in -(π/2)..π/2, v i j x)) := by
  have h (i j : ℕ) :
      Continuous (fun x => C₀ i j * u i j x + C₁ i j * v i j x) :=
    ((hu i j).const_mul _).add ((hv i j).const_mul _)
  rw [intervalIntegral.integral_finsetSum (fun i _ =>
    (continuous_finsetSum _ (fun j _ => h i j)).intervalIntegrable _ _)]
  apply sum_congr rfl
  intro i _
  rw [intervalIntegral.integral_finsetSum (fun j _ => (h i j).intervalIntegrable _ _)]
  apply sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_add (((hu i j).const_mul _).intervalIntegrable _ _)
    (((hv i j).const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

theorem test_eq (C₀ C₁ : ℕ → ℕ → ℝ) : test C₀ C₁ = observed C₀ C₁ := by
  have h (a : ℝ) (x : ℝ) (i j : ℕ) : Continuous (fun y => probe x y * wave a i j x y) := by
    have hw := W_cont (show 1 < low by norm_num [low])
    unfold probe wave
    fun_prop
  funext k
  have hin (x : ℝ) :
      (∫ y in -(π/2)..π/2, probe x y * signal C₀ C₁ k x y) =
      ∑ i ∈ range k, ∑ j ∈ range k,
        (C₀ i j * slice 0 i j x + C₁ i j * slice (2/5) i j x) := by
    simp only [signal, mul_sum, mul_add]
    simp_rw [mul_left_comm (probe x _) (C₀ _ _), mul_left_comm (probe x _) (C₁ _ _)]
    rw [integrate_cut (h 0 x) (h (2/5) x)]
    simp only [inner_wave]
  unfold test observed
  simp_rw [hin]
  rw [integrate_cut (slice_cont 0) (slice_cont (2/5))]
  simp only [outer_wave]

/-- In a positive reflection-symmetric spectrum with no integer level one,
a single limiting integral kills every nonconstant integer wave, even
in the presence of arbitrary waves with offset two fifths. -/
theorem spacelike_exclusion {C₀ C₁ : ℕ → ℕ → ℝ} (hc : ∀ m n, 0 ≤ C₀ m n)
    (hs : ∀ m n, C₀ m n = C₀ n m) (hole : ∀ n, C₀ 1 n = 0)
    (h : Tendsto (test C₀ C₁) atTop (𝓝 0))
    (m n : ℕ) (hne : m ≠ 0 ∨ n ≠ 0) : C₀ m n = 0 := by
  rw [test_eq] at h
  exact exclude_of_test hc hs hole h m n hne

end Quench.Neutral
