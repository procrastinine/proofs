import Kpz.Headline.Trace
import Kpz.Headline.Moment
import Kpz.Profile.WaveStepSum

/-!
# Positivity at each physical time

The first moment is an integral of one minus the response. Its translate
by the triangular average gives a covariance whose sum over any finite
set of pairs is nonnegative, even for signed spin correlations.
-/

noncomputable section

open Set Real Matrix MeasureTheory Filter
open scoped Topology

namespace Kpz.Headline

open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.UniformColour.Certificate.Clock

variable {d : ℕ} {q : Matrix (Fin d) (Fin d) ℂ} {c : ℝ → ℤ → ℝ}

/-- The spatial moment identity also gives integrability at the singular frequency. -/
theorem Thermodynamic.first_height (h : Thermodynamic q c) (hd : 2 ≤ d)
    (hh : qᴴ = q) (hn : q ≠ 0) (ht : trace q = 0) (N : ℝ) :
    Integrable (fun k => 2*(1-rescaled c N k)) momentumMeasure ∧
    firstHeight c N = ∫ k, 2*(1-rescaled c N k) ∂momentumMeasure := by
  let y := fun j : ℤ => (j:ℝ)/N^2
  let U := fun (j : ℤ) (k : ℝ) => ‖1-phase (y j*k)‖^2 * c (N^3) j
  have hsum := h.summable hd hh ht (N^3)
  have hs : Summable (c (N^3)) := by
    apply Summable.of_norm
    refine Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_) hsum
    rw [Real.norm_eq_abs]
    exact le_mul_of_one_le_left (abs_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))
  have he (k : ℝ) : 2*(1-rescaled c N k) = ∑' j, U j k := by
    have hb : Summable (fun j : ℤ => cos (k/N^2*j) * c (N^3) j) := by
      apply Summable.of_norm
      refine Summable.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_) hs.norm
      exact (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
        (by rw [Real.norm_eq_abs]; exact abs_cos_le_one _))
    rw [rescaled,← h.total hd hh hn ht (N^3), ← hs.tsum_sub hb, ← tsum_mul_left]
    refine tsum_congr fun j => ?_
    dsimp [U,y]
    rw [(Window.chord_cost _ _).1,show (j:ℝ)/N^2*k = k/N^2*j by ring]
    ring
  have hi (j : ℤ) : Integrable (U j) momentumMeasure := (chord_mass _).1.mul_const _
  have hm : Summable fun j => ∫ k, ‖U j k‖ ∂momentumMeasure := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun j => ?_) (hsum.div_const (N^2))
    have hu (k : ℝ) : ‖U j k‖ = ‖1-phase (y j*k)‖^2 * |c (N^3) j| := by
      unfold U
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)]
    simp_rw [hu]
    rw [integral_mul_const,(chord_mass _).2]
    dsimp [y]
    rw [abs_div,abs_of_nonneg (sq_nonneg N),div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    nlinarith [sq_nonneg (|(j:ℝ)|-1),sq_abs (j:ℝ)]
  simp_rw [he]
  refine ⟨Kpz.Profile.Step.sum_integrable hi hm,?_⟩
  rw [← integral_tsum_of_summable_integral_norm hi hm]
  refine tsum_congr fun j => ?_
  unfold U
  rw [integral_mul_const,(chord_mass _).2]

theorem Thermodynamic.height_excess (h : Thermodynamic q c) (hd : 2 ≤ d)
    (hh : qᴴ = q) (hn : q ≠ 0) (ht : trace q = 0) (N x : ℝ) :
    height c N x - |x| = ∫ k, 2*(1-rescaled c N k) * cos (x*k) ∂momentumMeasure := by
  obtain ⟨hi,hm⟩ := h.first_height hd hh hn ht N
  have hb := h.abs_rescaled_le_one hd hh hn ht N
  have hf := increment_integrable (measurable_rescaled c N) hb x
  have hadd : Integrable (fun k => 2*(1-rescaled c N k) +
      ‖1-phase (x*k)‖^2*rescaled c N k) momentumMeasure := hi.add hf
  rw [height,hm,cosineIncrement,←(chord_mass x).2,← integral_add hi hf,
    ← integral_sub hadd (chord_mass x).1]
  apply integral_congr_ae
  filter_upwards with k
  rw [(Window.chord_cost x k).1]
  ring

private lemma pair_nonneg (n : ℕ) (t : Fin n → ℝ) (k v : ℝ) (hv : v ≤ 1) :
    0 ≤ ∑ i, ∑ j, 2*(1-v) * cos ((t i-t j)*k) := by
  have he : (∑ i, ∑ j, 2*(1-v) * cos ((t i-t j)*k)) =
      2*(1-v)*((∑ i, cos (t i*k))^2 + (∑ i, sin (t i*k))^2) := by
    simp only [sub_mul,cos_sub, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  rw [he]
  exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hv)) (by positivity)

/-- There is no dimension threshold or large-time assumption in this inequality. -/
theorem Thermodynamic.height_positive (h : Thermodynamic q c) (hd : 2 ≤ d)
    (hh : qᴴ = q) (hn : q ≠ 0) (ht : trace q = 0) (N : ℝ) (n : ℕ) (t : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ j, (height c N (t i-t j) - |t i-t j|) := by
  let U := fun x k : ℝ => 2*(1-rescaled c N k) * cos (x*k)
  have hi := (h.first_height hd hh hn ht N).1
  have hb := h.abs_rescaled_le_one hd hh hn ht N
  have hj (x : ℝ) : Integrable (U x) momentumMeasure :=
    hi.mul_bdd (by fun_prop) (c:=1) (.of_forall fun k =>
      by rw [Real.norm_eq_abs];exact abs_cos_le_one _)
  have he (x : ℝ) : height c N x - |x| = ∫ k, U x k ∂momentumMeasure :=
    h.height_excess hd hh hn ht N x
  simp_rw [he]
  have hrow (i : Fin n) : Integrable (fun k => ∑ j, U (t i - t j) k) momentumMeasure :=
    integrable_finsetSum _ fun j _ => hj _
  have hh' (i : Fin n) : (∑ j, ∫ k, U (t i-t j) k ∂momentumMeasure) =
      ∫ k, ∑ j, U (t i - t j) k ∂momentumMeasure :=
    (integral_finsetSum _ fun j _ => hj _).symm
  simp_rw [hh']
  rw [← integral_finsetSum _ (fun i _ => hrow i)]
  exact integral_nonneg (fun k => pair_nonneg n t k _ ((le_abs_self _).trans (hb k)))

end Kpz.Headline
