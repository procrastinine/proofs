import Kpz.Transport.ScalarBands
import Kpz.Transport.ScalarComparison
import Kpz.Transport.TimeAverage

/-! # The zero-wavevector second moment in the scalar model -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction
namespace Kpz.Transport.Scalar

open Kpz.ZeroMomentum

def secondMoment (t : ℝ) := ∫ w, kernT t w ∂zeroCurrent

private lemma inv_sq_band {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) :
    ∫ w, |w|^(-2:ℝ) ∂density (2/3) h 1 = h^(-(4/3:ℝ))-1 := by
  have hn : 0 ≤ h^(-(4/3:ℝ))-1 := by
    have H := Real.rpow_le_rpow_of_nonpos hh hh1 (by norm_num : -(4/3:ℝ) ≤ 0)
    simpa using H
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun w => Real.rpow_nonneg (abs_nonneg w) _)
    ((by fun_prop : Measurable (fun w : ℝ => |w|^(-2:ℝ))).aestronglyMeasurable)]
  change (moment (-2) (density (2/3) h 1)).toReal = _
  rw [density,moment_symm,moment_smul,moment_band _ _ _ _ hh.le,band_univ hh.le hh1 (Or.inr ⟨hh,by norm_num⟩)]
  norm_num only [show (-2:ℝ) + -(1/3:ℝ) + 1 = -(4/3:ℝ) by norm_num,Real.one_rpow,
    ENNReal.toReal_mul,ENNReal.toReal_ofNat,ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 2/3),
    ENNReal.toReal_ofReal (by nlinarith : 0 ≤ (1-h^(-(4/3:ℝ)))/ -(4/3:ℝ))]
  ring

private lemma kern_low {t w : ℝ} (hw : |w*t| ≤ 1) : (11/12:ℝ)*t^2 ≤ kernT t w := by
  by_cases h : w = 0
  · simp [h,kernT]; nlinarith [sq_nonneg t]
  · rw [kernT,if_neg h,le_div_iff₀ (sq_pos_of_ne_zero h)]
    nlinarith [cosine_quadratic_lower hw]

private lemma kern_high {t w : ℝ} (hw : w ≠ 0) : kernT t w ≤ 4*|w|^(-2:ℝ) := by
  rw [kernT,if_neg hw,Real.rpow_neg (abs_nonneg _),Real.rpow_two,sq_abs,← div_eq_mul_inv]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith [Real.neg_one_le_cos (w*t)]

theorem second_moment_growth {t : ℝ} (ht : 1 ≤ t) :
    t*Real.log t ≤ (11/6:ℝ)*t^(4/3:ℝ) ∧
    (11/6:ℝ)*t^(4/3:ℝ) ≤ secondMoment t ∧ secondMoment t ≤ 6*t^(4/3:ℝ) := by
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  let h := t⁻¹
  have hh : 0 < h := inv_pos.mpr ht0
  have hh1 : h ≤ 1 := inv_le_one_of_one_le₀ ht
  let μ := density (2/3) 0 h
  let ν := density (2/3) h 1
  have mμ : μ univ = ENNReal.ofReal (2*h^(2/3:ℝ)) := by
    rw [show μ = density (2/3) 0 h from rfl,density_mass (by norm_num) le_rfl hh.le]
    norm_num
  have : IsFiniteMeasure μ := ⟨by rw [mμ]; finiteness⟩
  have : IsFiniteMeasure ν := ⟨by rw [show ν = density (2/3) h 1 from rfl,density_mass (by norm_num) hh.le hh1]; finiteness⟩
  have hsplit : secondMoment t = (∫ w, kernT t w ∂μ) + ∫ w, kernT t w ∂ν := by
    change ∫ w, kernT t w ∂density (2/3) 0 1 = _
    rw [← density_add hh.le hh1]
    exact integral_add_measure ((kernB t).integrable μ) ((kernB t).integrable ν)
  have hB : ∀ᵐ w ∂μ, w ∈ Icc (-h) h := ae_iff.mpr (symm_band_supported (by norm_num) le_rfl hh.le)
  have hF : ∀ᵐ w ∂ν, h ≤ |w| := by
    apply ae_iff.mpr (density_supported (show MeasurableSet {z : ℝ | h ≤ |z|} from measurableSet_le measurable_const measurable_abs)
      (by ext z; simp) (show Ioc h 1 ⊆ {z : ℝ | h ≤ |z|} from fun z hz => hz.1.le.trans (le_abs_self z)))
  have near_eq (u : ℝ) : ∫ _ : ℝ, u ∂μ = 2*h^(2/3:ℝ)*u := by
    rw [integral_const,smul_eq_mul,measureReal_def,mμ,ENNReal.toReal_ofReal (by positivity)]
  have hlo : 2*h^(2/3:ℝ)*((11/12)*t^2) ≤ ∫ w, kernT t w ∂μ := by
    rw [← near_eq]
    apply integral_mono_ae (integrable_const _) ((kernB t).integrable μ)
    filter_upwards [hB] with w hw
    apply kern_low
    rw [abs_mul,abs_of_pos ht0]
    exact (le_div_iff₀ ht0).mp (by simpa [h,one_div] using abs_le.mpr hw)
  have hup : (∫ w, kernT t w ∂μ) ≤ 2*h^(2/3:ℝ)*t^2 := by
    rw [← near_eq]; exact integral_mono ((kernB t).integrable μ) (integrable_const _) (kernT_le t)
  have htint : Integrable (fun w : ℝ => |w|^(-2:ℝ)) ν := by
    apply (integrable_const (h^(-2:ℝ))).mono' ((by fun_prop : Measurable (fun w : ℝ => |w|^(-2:ℝ))).aestronglyMeasurable)
    filter_upwards [hF] with w hw
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_rpow_of_nonpos hh hw (by norm_num)
  have htail : (∫ w, kernT t w ∂ν) ≤ 4*(h^(-(4/3:ℝ))-1) := by
    rw [← inv_sq_band hh hh1,← integral_const_mul]
    exact integral_mono_ae ((kernB t).integrable ν) (htint.const_mul 4)
      (hF.mono fun w hw => kern_high ((abs_pos.mp (hh.trans_le hw))))
  have hpos : 0 ≤ ∫ w, kernT t w ∂ν := integral_nonneg (kernT_nonneg t)
  have hprod : h^(2/3:ℝ)*t^2 = t^(4/3:ℝ) := by
    rw [show h = t⁻¹ from rfl,Real.inv_rpow ht0.le,← Real.rpow_neg ht0.le,← Real.rpow_two,← Real.rpow_add ht0]
    congr 1; norm_num
  have hpow : h^(-(4/3:ℝ)) = t^(4/3:ℝ) := by
    rw [show h = t⁻¹ from rfl,Real.inv_rpow ht0.le,Real.rpow_neg ht0.le,inv_inv]
  have hlog := Real.log_le_sub_one_of_pos (x := t^(1/3:ℝ)/Real.exp 1) (by positivity)
  rw [Real.log_div (by positivity) (by positivity),Real.log_rpow ht0,Real.log_exp] at hlog
  have hlog' : Real.log t ≤ (11/6:ℝ)*t^(1/3:ℝ) := by
    have he : 2 ≤ Real.exp 1 := by have := Real.add_one_le_exp (1:ℝ); linarith
    have := div_le_div_of_nonneg_left (Real.rpow_nonneg ht0.le (1/3:ℝ)) (by norm_num : (0:ℝ)<2) he
    linarith [Real.rpow_nonneg ht0.le (1/3:ℝ)]
  have h4 : t*t^(1/3:ℝ) = t^(4/3:ℝ) := by
    nth_rw 1 [← Real.rpow_one t]; rw [← Real.rpow_add ht0]; congr 1; norm_num
  rw [hsplit]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hlog' ht0.le]
  · rw [hpow] at htail; constructor <;> nlinarith

end Kpz.Transport.Scalar
