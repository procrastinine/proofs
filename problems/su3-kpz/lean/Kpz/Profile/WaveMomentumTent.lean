module

public import Kpz.Profile.WaveMomentumWindow
public import Kpz.Profile.WaveMomentumTest
public import Kpz.Profile.WaveUniformShape
public import Kpz.Profile.WaveStepSinc

/-!
# From a momentum increment to a triangular spatial weight

The squared chord at separation x is integrable for dk/(2πk²).
Its cosine transform is the overlap length of two intervals of
length |x|. This identity applies at every scale and uses no
information about the distribution of dynamical frequencies.
-/

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology ENNReal

namespace Kpz.Profile.UniformColour.Certificate.Clock

open Kpz.Transport Kpz.Profile.Step

def cosineIncrement (R : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ k, ‖1 - phase (x*k)‖^2 * R k ∂momentumMeasure

/-- Length of overlap of two intervals of length |x| separated by y. -/
def tent (x y : ℝ) : ℝ := max (|x| - |y|) 0

lemma tent_bound (x y : ℝ) : |tent x y| ≤ |x| := by
  rw [tent, abs_of_nonneg (le_max_right _ _)]
  exact max_le (sub_le_self _ (abs_nonneg _)) (abs_nonneg _)

lemma chord_mass (x : ℝ) :
    Integrable (fun k => ‖1-phase (x*k)‖^2) momentumMeasure ∧
    (∫ k, ‖1-phase (x*k)‖^2 ∂momentumMeasure) = |x| := by
  by_cases hx : x = 0
  · simp [hx,phase]
  have hm : Measurable (fun k => ENNReal.ofReal (weight 1 k / (2*π))) := by
    unfold weight
    fun_prop
  have hn (k : ℝ) : 0 ≤ weight 1 k / (2*π) := div_nonneg (weight_nonneg _ _) (by positivity)
  have he (k : ℝ) : (weight 1 k / (2*π)) * ‖1-phase (x*k)‖^2 =
      x^2/π * sincSquare (x*k) := by
    by_cases hk : k = 0
    · simp [hk,phase,sincSquare]
    rw [(Window.chord_cost x k).1, weight, show (-1-1:ℝ) = -2 by norm_num,
      Real.rpow_neg (abs_nonneg _), Real.rpow_two, sq_abs, sincSquare]
    field_simp
  rw [momentumMeasure,integrable_withDensity_iff_integrable_smul' hm (by simp),
    integral_withDensity_eq_integral_toReal_smul hm (by simp)]
  simp only [smul_eq_mul, ENNReal.toReal_ofReal (hn _), he]
  refine ⟨((integrable_comp_mul_left_iff sincSquare hx).mpr sincSquare_integrable).const_mul _,?_⟩
  have hmass : (∫ k, sincSquare k) = π := by
    have hi := integral_comp_abs (f := sincSquare)
    simp only [sincSquare_mass] at hi
    have hs (k : ℝ) : sincSquare |k| = sincSquare k := by simp [sincSquare]
    simp_rw [hs] at hi
    linarith
  rw [integral_const_mul, Measure.integral_comp_mul_left, smul_eq_mul, hmass, abs_inv]
  have hpos := abs_pos.mpr hx
  field_simp
  rw [sq_abs]

variable {R : ℝ → ℝ}

lemma increment_integrable (hm : Measurable R) (hb : ∀ k, |R k| ≤ 1) (x : ℝ) :
    Integrable (fun k => ‖1-phase (x*k)‖^2 * R k) momentumMeasure :=
  (chord_mass x).1.mul_bdd hm.aestronglyMeasurable (c := 1)
    (.of_forall fun k => by rw [Real.norm_eq_abs]; exact hb k)

private lemma chord_identity (x y k : ℝ) :
    ‖1-phase (x*k)‖^2 * cos (k*y) =
      (‖1-phase ((x+y)*k)‖^2 + ‖1-phase ((x-y)*k)‖^2)/2 - ‖1-phase (y*k)‖^2 := by
  rw [(Window.chord_cost _ _).1, (Window.chord_cost _ _).1,
    (Window.chord_cost _ _).1, (Window.chord_cost _ _).1, add_mul x y k, sub_mul x y k,
    cos_add, cos_sub, mul_comm k y]
  ring

lemma tent_abs (x y : ℝ) : (|x+y|+|x-y|)/2 - |y| = tent x y := by
  rw [tent]
  rcases le_total |x| |y| with h|h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    rcases le_total 0 y with hy|hy
    · rw [abs_of_nonneg hy, abs_le] at h
      rw [abs_of_nonneg hy, abs_of_nonneg (by linarith : 0 ≤ x+y),
        abs_of_nonpos (by linarith : x-y ≤ 0)]
      ring
    rw [abs_of_nonpos hy, abs_le] at h
    rw [abs_of_nonpos hy, abs_of_nonpos (by linarith : x+y ≤ 0),
      abs_of_nonneg (by linarith : 0 ≤ x-y)]
    ring
  rw [max_eq_left (sub_nonneg.mpr h)]
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx, abs_le] at h
    rw [abs_of_nonneg hx, abs_of_nonneg (by linarith : 0 ≤ x+y),
      abs_of_nonneg (by linarith : 0 ≤ x-y)]
    ring
  rw [abs_of_nonpos hx, abs_le] at h
  rw [abs_of_nonpos hx, abs_of_nonpos (by linarith : x+y ≤ 0),
    abs_of_nonpos (by linarith : x-y ≤ 0)]
  ring

lemma cosine_tent (x y : ℝ) : cosineIncrement (fun k => cos (k*y)) x = tent x y := by
  have hi := (chord_mass (x+y)).1
  have hj := (chord_mass (x-y)).1
  have hk := (chord_mass y).1
  rw [cosineIncrement]
  simp_rw [chord_identity]
  have hu : Integrable (fun k => ‖1-phase ((x+y)*k)‖^2 + ‖1-phase ((x-y)*k)‖^2)
      momentumMeasure := hi.add hj
  rw [integral_sub (hu.div_const _) hk, integral_div, integral_add hi hj,
    (chord_mass _).2, (chord_mass _).2, (chord_mass _).2, tent_abs]

/-- At finite scale the increment measures a triangular average of the
spatially translated correlations. -/
theorem cosine_series {c : ℤ → ℝ} (hc : Summable c) (N x : ℝ) :
    cosineIncrement (fun k => ∑' y : ℤ, cos (k/N^2*y) * c y) x =
      ∑' y : ℤ, tent x (y/N^2) * c y := by
  let F (y : ℤ) (k : ℝ) := ‖1-phase (x*k)‖^2 * cos (k/N^2*y) * c y
  have hb (y : ℤ) (k : ℝ) : ‖F y k‖ ≤ ‖1-phase (x*k)‖^2 * ‖c y‖ := by
    unfold F
    rw [norm_mul, norm_mul, norm_pow, Real.norm_of_nonneg (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _)
      (by rw [Real.norm_eq_abs]; exact abs_cos_le_one _)) (norm_nonneg _)
  have hi (y : ℤ) : Integrable (F y) momentumMeasure :=
    ((chord_mass x).1.mul_const ‖c y‖).mono' (by unfold F phase; fun_prop) (.of_forall (hb y))
  have hsum : Summable fun y => ∫ k, ‖F y k‖ ∂momentumMeasure := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun y => ?_) (hc.norm.mul_left |x|)
    have h := integral_mono (hi y).norm ((chord_mass x).1.mul_const ‖c y‖) (hb y)
    rwa [integral_mul_const, (chord_mass _).2] at h
  have h (k : ℝ) : ‖1-phase (x*k)‖^2 * (∑' y : ℤ, cos (k/N^2*y) * c y) =
      ∑' y : ℤ, F y k := by
    rw [← tsum_mul_left]
    exact tsum_congr fun y => by rw [← mul_assoc]
  rw [cosineIncrement]
  simp_rw [h]
  rw [← integral_tsum_of_summable_integral_norm hi hsum]
  refine tsum_congr fun y => ?_
  unfold F
  rw [integral_mul_const, ← cosine_tent, cosineIncrement]
  congr 1
  apply integral_congr_ae
  filter_upwards with k
  rw [show k/N^2*y = k*((y:ℝ)/N^2) by ring]

/-- The triangular average against an even trial density equals the
change in its mean distance. No scaling law is needed. -/
theorem cosine_potential {w : ℝ → ℝ} (hw : Shape w) (hn : ∀ y, 0 ≤ w y)
    (hi : Integrable (fun y => |y| * w y)) (a x : ℝ) :
    cosineIncrement (fun k => cosine w (a*k)) x = potential w a x - potential w a 0 := by
  let F (k y : ℝ) := ‖1-phase (x*k)‖^2 * cos (k*(a*y)) * w y
  have hwc := hw.continuous
  have hiF : Integrable (Function.uncurry F) (momentumMeasure.prod volume) := by
    refine ((chord_mass x).1.mul_prod hw.integrable).mono'
      (by dsimp only [F, Function.uncurry, phase]; fun_prop) ?_
    filter_upwards with p
    simp only [F, Function.uncurry, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (‖1-phase (x*p.1)‖)),
      abs_of_nonneg (hn _)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (sq_nonneg _) (abs_cos_le_one _)) (hn _)
  have hk (k : ℝ) : (∫ y, F k y) = ‖1-phase (x*k)‖^2 * cosine w (a*k) := by
    simp_rw [F, mul_assoc, show ∀ y : ℝ, k*(a*y) = a*k*y by intro y; ring]
    rw [integral_const_mul, cosine]
  have hy (y : ℝ) : (∫ k, F k y ∂momentumMeasure) = tent x (a*y) * w y := by
    unfold F
    rw [integral_mul_const, ← cosine_tent, cosineIncrement]
  rw [cosineIncrement]
  simp_rw [← hk]
  rw [integral_integral_swap hiF]
  simp_rw [hy]
  have hev : potential w a (-x) = potential w a x := by
    rw [potential, ← integral_neg_eq_self _ volume, potential]
    exact integral_congr_ae (.of_forall fun y => by
      dsimp only
      rw [hw.even y, show a*(-y)- -x = -(a*y-x) by ring, abs_neg])
  have he (y : ℝ) : tent x (a*y) * w y =
      (|a*y- -x| * w y + |a*y-x| * w y)/2 - |a*y-0| * w y := by
    rw [← tent_abs, sub_neg_eq_add, add_comm x, abs_sub_comm x, sub_zero]
    ring
  simp_rw [he]
  have hu : Integrable (fun y => |a*y- -x| * w y + |a*y-x| * w y) :=
    (potential_integrable hn hw.integrable hi a (-x)).add
      (potential_integrable hn hw.integrable hi a x)
  rw [integral_sub (hu.div_const _) (potential_integrable hn hw.integrable hi a 0),
    integral_div, integral_add (potential_integrable hn hw.integrable hi a (-x))
      (potential_integrable hn hw.integrable hi a x)]
  change (potential w a (-x) + potential w a x)/2 - potential w a 0 = _
  rw [hev]
  ring

end Kpz.Profile.UniformColour.Certificate.Clock
