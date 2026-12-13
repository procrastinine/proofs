import Kpz.Profile.ScatterCellEstimate

/-!
# The two Green weights used in the profile

The frequency weight is the negative rapidity derivative of the
momentum weight. Multiplication by the probability of taking the
width branch cancels the height dependence of the numerator. This
simplification leaves two shifted quadratic denominators.
-/

noncomputable section

open Set Real
open scoped ContDiff

namespace Kpz.Profile.Scatter.Cell

/-- The smooth width cutoff used in the summation by parts. -/
structure Cutoff where
  c : ℝ → ℝ
  smooth : ContDiff ℝ ∞ c
  range : ∀ x, c x ∈ Icc 0 1
  left : ∀ x, x ≤ 1 → c x = 1
  right : ∀ x, 2 ≤ x → c x = 0

def smoothCutoff : Cutoff where
  c x := smoothTransition (2 - x)
  smooth := Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  range x := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  left _ h := Real.smoothTransition.one_of_one_le (by linarith)
  right _ h := Real.smoothTransition.zero_of_nonpos (by linarith)

def denominator (b u : ℝ) := u ^ 2 + b ^ 2 / 4

lemma denominator_pos {b : ℝ} (hb : 0 < b) (u : ℝ) : 0 < denominator b u := by
  unfold denominator
  positivity

/-- Index zero denotes the original Green function and index one its
negative derivative in u. -/
def rational (j : Fin 2) (z u A B : ℝ) :=
  z / (A * B) * if j = 0 then 1 else 2 * u * (A⁻¹ + B⁻¹)

lemma rational_derivative (z b c u : ℝ) (hb : 0 < b) (hc : 0 < c) :
    HasDerivAt (fun v => rational 0 z v (denominator b v) (denominator c v))
      (-rational 1 z u (denominator b u) (denominator c u)) u := by
  have h (a : ℝ) : HasDerivAt (denominator a) (2 * u) u := by
    exact (((hasDerivAt_id' u).pow 2).add_const (a ^ 2 / 4)).congr_deriv (by norm_num)
  have hx := (denominator_pos hb u).ne'
  have hy := (denominator_pos hc u).ne'
  simp only [rational, ite_true, mul_one, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)]
  refine ((hasDerivAt_const u z).div ((h b).mul (h c)) (mul_ne_zero hx hy)).congr_deriv ?_
  simp only [Pi.mul_apply]
  field_simp
  ring

def green (d a : ℕ) (j : Fin 2) (s u : ℝ) :=
  rational j ((s + d - a) * (s + a) / (2 * π * d)) u
    (denominator (s + a - 1) u) (denominator (s + a + 1) u)

def branch (d a : ℕ) (s : ℝ) :=
  (a : ℝ) * (d - (a : ℝ)) / ((s + a) * (s + d - a))

def widthGreen (d a : ℕ) (j : Fin 2) (s u : ℝ) :=
  rational j (s * (s + d) / (2 * π * d)) u
    (denominator (s + a - 1) u) (denominator (s + a + 1) u)

def continuumGreen (d : ℕ) (j : Fin 2) (r v : ℝ) :=
  rational j (r ^ 2 / (2 * π * d)) v (denominator r v) (denominator r v)

variable {d a : ℕ} {s r : ℝ}

lemma green_derivative (ha : 1 ≤ a) (hs : 0 < s) (u : ℝ) :
    HasDerivAt (green d a 0 s) (-green d a 1 s u) u := by
  have hh : 1 ≤ (a : ℝ) := by exact_mod_cast ha
  exact rational_derivative _ _ _ _ (by linarith) (by linarith)

lemma continuumGreen_derivative (hr : 0 < r) (v : ℝ) :
    HasDerivAt (continuumGreen d 0 r) (-continuumGreen d 1 r v) v :=
  rational_derivative _ _ _ _ hr hr

lemma widthGreen_eq (ha : a ≤ d) (hs : 0 < s) (j : Fin 2) (u : ℝ) :
    widthGreen d a j s u = (1 - branch d a s) * green d a j s u := by
  have hx : 0 < s + d - a := by linarith [show (a : ℝ) ≤ d by exact_mod_cast ha]
  have hy : 0 < s + a := by positivity
  have he : (1 - branch d a s) * ((s + d - a) * (s + a)) = s * (s + d) := by
    rw [branch]
    field_simp
    ring
  simp only [widthGreen, green, rational, ← mul_assoc, ← mul_div_assoc, he]

lemma continuumGreen_zero (d : ℕ) (r v : ℝ) :
    continuumGreen d 0 r v = r ^ 2 / (2 * π * d * (v ^ 2 + r ^ 2 / 4) ^ 2) := by
  simp [continuumGreen, rational, denominator, div_div, sq]

end Kpz.Profile.Scatter.Cell
