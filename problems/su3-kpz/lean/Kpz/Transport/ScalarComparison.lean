import Kpz.Transport.ScalarSupport
import Kpz.ZeroMomentum.Split
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Quantitative convergence of the scalar currents -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction
namespace Kpz.Transport.Scalar

open Kpz.ZeroMomentum

lemma integral_core_comparison {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    {x y M : ℝ} (h : Parameters x y) (f : ℝ →ᵇ E)
    (hf : ∀ w ∈ Icc (-(x^6)) (x^6), ‖f w - f 0‖ ≤ M) :
    ‖(∫ w, f w ∂I x y) - ∫ w, f w ∂zeroCurrent‖ ≤ 4*x^4*M := by
  haveI : IsFiniteMeasure (core x y) := ⟨by rw [core_univ h]; exact ENNReal.ofReal_lt_top⟩
  haveI : IsFiniteMeasure (zeroCore x) := ⟨by rw [zeroCore_univ h.x_pos]; exact ENNReal.ofReal_lt_top⟩
  haveI : IsFiniteMeasure (outer x) := ⟨by
    have hu := I_univ h
    rw [I_decomp,Measure.add_apply] at hu
    exact (le_add_self : outer x univ ≤ core x y univ + outer x univ).trans_lt (hu ▸ by norm_num)⟩
  let r := fun w => f w - f 0
  have hres (ν : Measure ℝ) [IsFiniteMeasure ν] (hu : ν univ = ENNReal.ofReal (2*x^4))
      (hs : ν (Icc (-(x^6)) (x^6))ᶜ = 0) : ‖∫ w, r w ∂ν‖ ≤ M*(2*x^4) := by
    have hh : ∀ᵐ w ∂ν, w ∈ Icc (-(x^6)) (x^6) := ae_iff.mpr hs
    have hb := norm_integral_le_of_norm_le_const (hh.mono fun w hw => hf w hw)
    rwa [Measure.real,hu,ENNReal.toReal_ofReal (by positivity)] at hb
  have hd (ν : Measure ℝ) [IsFiniteMeasure ν] (hu : ν univ = ENNReal.ofReal (2*x^4)) :
      ∫ w, r w ∂ν = (∫ w, f w ∂ν) - (2*x^4) • f 0 := by
    rw [show r = fun w => f w - f 0 from rfl,integral_sub (f.integrable ν) (integrable_const _),
      integral_const,Measure.real,hu,ENNReal.toReal_ofReal (by positivity)]
  rw [I_decomp,zero_decomp h.x_pos.le h.x_le,integral_add_measure (f.integrable _) (f.integrable _),
    integral_add_measure (f.integrable _) (f.integrable _),add_sub_add_right_eq_sub]
  calc _ = ‖(∫ w, r w ∂core x y) - ∫ w, r w ∂zeroCore x‖ := by
             rw [hd _ (core_univ h),hd _ (zeroCore_univ h.x_pos),sub_sub_sub_cancel_right]
       _ ≤ ‖∫ w, r w ∂core x y‖ + ‖∫ w, r w ∂zeroCore x‖ := norm_sub_le _ _
       _ ≤ M*(2*x^4) + M*(2*x^4) := add_le_add
          (hres _ (core_univ h) (core_supported h)) (hres _ (zeroCore_univ h.x_pos) (zeroCore_supported x))
       _ = _ := by ring

theorem charFun_comparison {x y : ℝ} (h : Parameters x y) (t : ℝ) :
    ‖charFun (I x y) t - charFun zeroCurrent t‖ ≤ 4*x^10*|t| := by
  let f : ℝ →ᵇ ℂ := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun w : ℝ => Complex.exp ((t : ℂ)*w*Complex.I)) (by fun_prop) 1 (fun w => by
      rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I])
  have H := integral_core_comparison (M := x^6*|t|) h f (fun w hw => by
    change ‖Complex.exp ((t:ℂ)*w*Complex.I) - Complex.exp ((t:ℂ)*(0:ℝ)*Complex.I)‖ ≤ _
    simp only [Complex.ofReal_zero,mul_zero,zero_mul,Complex.exp_zero,← Complex.ofReal_mul]
    rw [mul_comm ((t*w:ℝ):ℂ) Complex.I]
    exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans (by
      rw [Real.norm_eq_abs,abs_mul,mul_comm]; gcongr; exact abs_le.mpr hw))
  rw [charFun_apply_real,charFun_apply_real]
  exact H.trans_eq (by ring)

lemma cos_quartic_upper (z : ℝ) : Real.cos z ≤ 1-z^2/2+z^4/24 := by
  let f (v : ℝ) := 1-v^2/2+v^4/24-Real.cos v
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    intro w hw
    have hd : deriv f w = Real.sin w - (w-w^3/6) := by
      dsimp [f]; simp (disch := fun_prop); ring
    rw [hd]
    exact sub_nonneg.mpr (Real.sin_ge_sub_cube (interior_subset hw))
  have hh := hm (show (0:ℝ) ∈ Ici 0 by simp) (abs_nonneg z) (abs_nonneg z)
  simp only [f,Real.cos_zero,zero_pow,zero_div,sub_zero,add_zero,sub_self,Real.cos_abs,
    sq_abs, show |z|^4 = z^4 by rw [show (4:ℕ) = 2*2 by decide,pow_mul,pow_mul,sq_abs]] at hh
  linarith

lemma kern_error (t w : ℝ) : |kernT t w - t^2| ≤ t^4*w^2/12 := by
  rw [abs_of_nonpos (sub_nonpos.mpr (kernT_le _ _))]
  by_cases h : w = 0
  · simp [h,kernT]
  · have he := cos_quartic_upper (w*t)
    simp only [kernT,if_neg h,neg_sub]
    rw [sub_le_comm,le_div_iff₀ (sq_pos_of_ne_zero h)]
    nlinarith

theorem kern_comparison {x y : ℝ} (h : Parameters x y) (t : ℝ) :
    |(∫ w, kernT t w ∂I x y) - ∫ w, kernT t w ∂zeroCurrent| ≤ x^16*t^4/3 := by
  have H := integral_core_comparison (M := t^4*(x^6)^2/12) h (kernB t) (fun w hw => by
    simp only [kernB_apply,show kernT t 0 = t^2 by simp [kernT],Real.norm_eq_abs]
    refine (kern_error t w).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sq_le_sq' hw.1 hw.2) (by positivity)) (by norm_num))
  exact H.trans_eq (by ring)

theorem current_weak_zero (f : ℝ →ᵇ ℝ) :
    Tendsto (fun k => ∫ w, f w ∂currentAt k) (𝓝 0) (𝓝 (∫ w, f w ∂zeroCurrent)) := by
  rw [← pure_sup_nhdsNE (0:ℝ),tendsto_sup]
  constructor
  · exact (show zeroCurrent = currentAt 0 from currentAt_zero.symm) ▸ tendsto_pure_nhds _ _
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hz : Tendsto (fun k => 4*(xAt k)^4*(2*‖f‖)) (𝓝[≠] 0) (𝓝 0) := by
      simpa [xAt,Function.comp_def] using
        ((((rootD_tendsto.comp logScale_tendsto).pow 4).const_mul 4).mul_const (2*‖f‖))
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hz
    filter_upwards [parameters_at,self_mem_nhdsWithin] with k hp hk
    rw [currentAt,if_neg (show k ≠ 0 from hk)]
    apply integral_core_comparison hp
    intro w hw
    exact (norm_sub_le _ _).trans (by linarith [f.norm_coe_le_norm w, f.norm_coe_le_norm 0])

end Kpz.Transport.Scalar
