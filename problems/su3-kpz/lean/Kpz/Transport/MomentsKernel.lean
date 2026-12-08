import Kpz.LaxChain.Transfer
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Fourier's positive-kernel representation of fractional signed spatial moments. -/

noncomputable section
open Filter MeasureTheory Set Real
open scoped Topology
namespace Kpz.Transport

def weight (p k : ℝ) := |k| ^ (-1 - p)
def fractionalKernel (p k : ℝ) := (1 - Real.cos k) * weight p k
def momentNormalizer (p : ℝ) := ∫ k in Ioi 0, fractionalKernel p k
def kernelMajorant (p k : ℝ) := min (k ^ 2) 2 * weight p k

theorem weight_nonneg (p k : ℝ) : 0 ≤ weight p k := Real.rpow_nonneg (abs_nonneg _) _

private theorem weighted_integrable {p : ℝ} (hp : 0 < p) (hp2 : p < 2) {f : ℝ → ℝ}
    (hm : Measurable f) (h0 : ∀ k, 0 ≤ f k) (hlo : ∀ k, f k ≤ k ^ 2) (hhi : ∀ k, f k ≤ 2) :
    IntegrableOn (fun k => f k * weight p k) (Ioi 0) := by
  have hm' : Measurable fun k => f k * weight p k := by unfold weight; fun_prop
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1)]
  apply IntegrableOn.union
  · have h : IntegrableOn (fun k : ℝ => k ^ (1-p)) (Ioc 0 1) := by
      rw [integrableOn_Ioc_iff_integrableOn_Ioo, intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one]
      linarith
    apply h.mono' hm'.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with k hk
    rw [Real.norm_of_nonneg (mul_nonneg (h0 _) (weight_nonneg _ _))]
    calc _ ≤ k ^ 2 * weight p k := mul_le_mul_of_nonneg_right (hlo _) (weight_nonneg _ _)
      _ = _ := by
        simp only [weight, abs_of_pos hk.1, ← Real.rpow_natCast k 2, ← Real.rpow_add hk.1]
        congr 1; norm_num; ring
  · have h := (integrableOn_Ioi_rpow_of_lt (show -1 - p < -1 by linarith) (zero_lt_one : (0:ℝ)<1)).const_mul 2
    apply h.mono' hm'.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    rw [Real.norm_of_nonneg (mul_nonneg (h0 _) (weight_nonneg _ _))]
    simpa [weight, abs_of_pos (zero_lt_one.trans (mem_Ioi.mp hk))] using
      mul_le_mul_of_nonneg_right (hhi k) (weight_nonneg p k)

theorem kernelMajorant_integrable {p : ℝ} (hp : 0 < p) (hp2 : p < 2) :
    IntegrableOn (kernelMajorant p) (Ioi 0) :=
  weighted_integrable hp hp2 (by fun_prop) (fun k => le_min (sq_nonneg k) (by norm_num))
    (fun _ => min_le_left _ _) (fun _ => min_le_right _ _)

theorem fractionalKernel_integrable {p : ℝ} (hp : 0 < p) (hp2 : p < 2) :
    IntegrableOn (fractionalKernel p) (Ioi 0) :=
  weighted_integrable hp hp2 (by fun_prop) (fun k => sub_nonneg.mpr (Real.cos_le_one k))
    (fun k => by nlinarith [Real.one_sub_sq_div_two_le_cos (x := k), sq_nonneg k])
    (fun k => by linarith [Real.neg_one_le_cos k])

theorem momentNormalizer_pos {p : ℝ} (hp : 0 < p) (hp2 : p < 2) : 0 < momentNormalizer p := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ (fun k => mul_nonneg (sub_nonneg.mpr (Real.cos_le_one k)) (weight_nonneg p k)))
    (fractionalKernel_integrable hp hp2)).mpr
  have hvol : 0 < volume (Ioo (0:ℝ) 1) := by rw [Real.volume_Ioo]; norm_num
  apply lt_of_lt_of_le hvol
  apply measure_mono
  intro k hk
  refine ⟨?_, hk.1⟩
  have hlo := one_sub_cos_ge (show |k| ≤ 1 by rw [abs_of_pos hk.1]; exact hk.2.le)
  have hcos : 0 < 1 - Real.cos k := lt_of_lt_of_le (mul_pos (by norm_num) (sq_pos_of_pos hk.1)) hlo
  exact (mul_pos hcos (Real.rpow_pos_of_pos (abs_pos.mpr hk.1.ne') _)).ne'

private theorem kernel_scale {x : ℝ} (hx : x ≠ 0) (p k : ℝ) :
    (1 - Real.cos (k*x)) * weight p k = |x| ^ (1+p) * fractionalKernel p (|x| * k) := by
  have hcos : Real.cos (k*x) = Real.cos (|x| * k) := by
    rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h, mul_comm]
    · rw [h, ← Real.cos_neg]; ring_nf
  rw [hcos]
  simp only [fractionalKernel, weight, abs_mul, abs_abs, Real.mul_rpow (abs_nonneg x) (abs_nonneg k)]
  have hc : |x| ^ (1+p) * |x| ^ (-1-p) = 1 := by
    rw [← Real.rpow_add (abs_pos.mpr hx), show 1+p+(-1-p) = 0 by ring, Real.rpow_zero]
  linear_combination -(1-Real.cos (|x| * k)) * |k| ^ (-1-p) * hc

theorem fractionalKernel_dilate {p : ℝ} (hp : 0 < p) (hp2 : p < 2) (x : ℝ) :
    IntegrableOn (fun k => (1 - Real.cos (k*x)) * weight p k) (Ioi 0) ∧
    (∫ k in Ioi 0, (1 - Real.cos (k*x)) * weight p k) = |x| ^ p * momentNormalizer p := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Real.zero_rpow hp.ne']
  simp_rw [kernel_scale hx]
  have hpos := abs_pos.mpr hx
  constructor
  · exact ((integrableOn_Ioi_comp_mul_left_iff (fractionalKernel p) 0 hpos).mpr
      (by simpa using fractionalKernel_integrable hp hp2)).const_mul _
  · rw [integral_const_mul, integral_comp_mul_left_Ioi _ _ hpos, mul_zero, smul_eq_mul,
      momentNormalizer, show 1+p = p+1 by ring, Real.rpow_add_one hpos.ne' p]
    field_simp

variable {c : Consts} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def spatialMoment (X : Chain c H) (p t : ℝ) := ∑' x : ℤ, |(x:ℝ)| ^ p * X.ct t x

theorem summable_spatialMoment (X : Chain c H) {p : ℝ} (hp : 0 < p) (hp2 : p < 2) (t : ℝ) :
    Summable (fun x : ℤ => |(x:ℝ)| ^ p * |X.ct t x|) := by
  apply Summable.of_nonneg_of_le (fun x => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _)) _ (X.ct_summable t)
  intro x
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  rcases le_total |(x:ℝ)| 1 with h | h
  · have := Real.rpow_le_one (abs_nonneg (x:ℝ)) h hp.le
    nlinarith [sq_nonneg (x:ℝ)]
  · have := Real.rpow_le_rpow_of_exponent_le h hp2.le
    rw [Real.rpow_two, sq_abs] at this
    linarith

theorem spatialMoment_formula (X : Chain c H) {p : ℝ} (hp : 0 < p) (hp2 : p < 2) (t : ℝ) :
    momentNormalizer p * spatialMoment X p t =
      ∫ k in Ioi 0, (1-Ckt X k t) * weight p k := by
  simp_rw [one_sub_Ckt, ← tsum_mul_right, mul_assoc]
  let f (x : ℤ) (k : ℝ) := X.ct t x * ((1 - Real.cos (k*x)) * weight p k)
  have hi (x : ℤ) : IntegrableOn (f x) (Ioi 0) := (fractionalKernel_dilate hp hp2 x).1.const_mul _
  have hn (x : ℤ) : ∫ k in Ioi 0, ‖f x k‖ = |X.ct t x| * (|(x:ℝ)| ^ p * momentNormalizer p) := by
    have he (k : ℝ) : ‖f x k‖ = |X.ct t x| * ((1 - Real.cos (k*x)) * weight p k) := by
      unfold f
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (weight_nonneg _ _))]
    simp_rw [he]
    rw [integral_const_mul, (fractionalKernel_dilate hp hp2 x).2]
  have hs : Summable fun x : ℤ => ∫ k in Ioi 0, ‖f x k‖ :=
    ((summable_spatialMoment X hp hp2 t).mul_right (momentNormalizer p)).congr (fun x => by rw [hn]; ring)
  change _ = ∫ k in Ioi 0, ∑' x : ℤ, f x k
  rw [← integral_tsum_of_summable_integral_norm hi hs, spatialMoment, ← tsum_mul_left]
  congr 1
  funext x
  simp only [f, integral_const_mul, (fractionalKernel_dilate hp hp2 x).2]
  ring

end Kpz.Transport
