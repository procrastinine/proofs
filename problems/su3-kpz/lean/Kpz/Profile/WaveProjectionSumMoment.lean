module

public import Kpz.Profile.WaveProjectionSumStep
public import Kpz.Profile.WaveSquareControl
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# From a trace exponential to operator moments

The trace controls the largest eigenvalue for a positive matrix.
Centering at the logarithm of the exponential moment then gives
all positive integer moments with an additive cost of the order.
-/

@[expose] public section

noncomputable section

open Matrix NormedSpace
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Kpz.Profile.UniformColour.Certificate.Square.ProjectionSum

variable {n : ℕ}

open MeasureTheory

lemma exp_norm_le_trace [NeZero n] {A : Operator n} (ha : 0 ≤ A) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (t * ‖A‖) ≤ traceExp (t • A) := by
  have hm : 0 ≤ t • A := smul_nonneg ht ha
  have h := hm.posSemidef.isHermitian
  have hs := CStarAlgebra.norm_mem_spectrum_of_nonneg _ hm
  rw [h.spectrum_real_eq_range_eigenvalues] at hs
  obtain ⟨i,hi⟩ := hs
  rw [norm_smul,Real.norm_of_nonneg ht] at hi
  rw [tr_exp h h,← hi]
  have hb (j k : Fin n) : 0 ≤ Real.exp (h.eigenvalues j) * overlapWeight h h j k :=
    mul_nonneg (Real.exp_pos _).le (Complex.normSq_nonneg _)
  refine le_trans ?_ (Finset.single_le_sum (f := fun j => ∑ k, Real.exp (h.eigenvalues j) *
    overlapWeight h h j k) (fun j _ => Finset.sum_nonneg fun k _ => hb j k)
    (Finset.mem_univ i))
  refine le_trans ?_ (Finset.single_le_sum (f := fun k => Real.exp (h.eigenvalues i) *
    overlapWeight h h i k) (fun k _ => hb i k) (Finset.mem_univ i))
  simp [overlapWeight,coord,basis_H]

private lemma excess_pow {q : ℕ} (hq : 0 < q) (z : ℝ) :
    (max z 0)^q ≤ (q : ℝ)^q * Real.exp z := by
  have hp : 0 < (q : ℝ) := by positivity
  rcases le_total z 0 with hl|hl
  · rw [max_eq_right hl,zero_pow hq.ne']
    positivity
  rw [max_eq_left hl]
  have hd : z / q ≤ Real.exp (z / q) := by linarith only [Real.add_one_le_exp (z / q)]
  rw [div_le_iff₀ hp,mul_comm] at hd
  simpa only [mul_pow,← Real.exp_nat_mul,mul_div_cancel₀ _ hp.ne'] using
    pow_le_pow_left₀ hl hd q

theorem control_of_exp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Z : Ω → ℝ} {q : ℕ} {A D : ℝ} (hq : 0 < q)
    (ha : 1 ≤ A) (hd : 0 < D) (hx : AEStronglyMeasurable X μ)
    (he : ∀ᵐ w ∂μ, Real.exp ((1/D) * ‖X w‖) ≤ Z w)
    (hz : Integrable Z μ) (hi : ∫ w, Z w ∂μ ≤ A) :
    Control μ q X (D * (Real.log A + q)) := by
  let Y := fun w => max ((1/D) * ‖X w‖ - Real.log A) 0
  have ha' : 0 < A := by linarith
  have hy : AEStronglyMeasurable Y μ :=
    ((hx.norm.const_mul (1/D)).sub (aestronglyMeasurable_const)).sup
      (aestronglyMeasurable_const)
  have hyz : ∀ᵐ w ∂μ, ‖Y w‖^q ≤ (q:ℝ)^q / A * Z w := by
    filter_upwards [he] with w hw
    rw [Real.norm_of_nonneg (show 0 ≤ Y w from le_max_right ..)]
    refine (excess_pow hq _).trans ?_
    rw [Real.exp_sub,Real.exp_log ha',← mul_div_assoc,div_mul_eq_mul_div ((q:ℝ)^q) A (Z w)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (q:ℝ)^q)) ha'.le
  have hiY : Integrable (fun w => ‖Y w‖^q) μ :=
    (hz.const_mul ((q:ℝ)^q/A)).mono' (hy.norm.pow _) (by
      filter_upwards [hyz] with w hw
      rwa [Real.norm_of_nonneg (by positivity : 0 ≤ ‖Y w‖^q)])
  have hY : Control μ q Y q := by
    refine Control.of_power hq (by positivity) hy hiY
      ((integral_mono_ae hiY (hz.const_mul _) hyz).trans ?_)
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (q:ℝ)^q/A)).trans_eq
      (div_mul_cancel₀ _ ha'.ne')
  apply (((Control.const hq (Real.log_nonneg ha)).add hY hq).scale hd.le).mono hx
  filter_upwards with w
  refine le_trans ?_ (Real.le_norm_self _)
  have hle : 1/D * ‖X w‖ - Real.log A ≤ Y w := le_max_left ..
  rw [one_div,inv_mul_eq_div,sub_le_iff_le_add,add_comm,div_le_iff₀ hd,mul_comm] at hle
  exact hle

end Kpz.Profile.UniformColour.Certificate.Square.ProjectionSum
