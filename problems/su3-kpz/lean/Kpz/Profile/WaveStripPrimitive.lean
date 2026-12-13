module

public import Kpz.Profile.WaveStripCover
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Reflections and primitives in the strip

The scalar analytic multiplier has modulus one at all rational points
after a common null set is discarded. The identity theorem gives
Schwarz reflection and excludes zeros throughout the strip. To choose
its logarithm measurably, we use the same rectangular integration
path for every multiplier.
-/
@[expose] public section
noncomputable section
open Complex Filter MeasureTheory Set Metric
open scoped Topology InnerProductSpace ComplexConjugate ENNReal

namespace Kpz.Profile.Cut

theorem strip_convex : Convex ℝ strip := by
  have h : strip = {z : ℂ | -(1/2 : ℝ) < z.im} ∩ {z : ℂ | z.im < 1/2} := by
    ext z
    simp only [strip,mem_ofPred_eq,mem_inter_iff,abs_lt]
  rw [h]
  exact (convex_halfSpace_gt imLm.isLinear _).inter (convex_halfSpace_lt imLm.isLinear _)

theorem strip_preconnected : IsPreconnected strip := strip_convex.isPreconnected

@[simp] theorem strip_zero : (0 : ℂ) ∈ strip := by simpa using strip_real 0

theorem strip_conj {z : ℂ} (hz : z ∈ strip) : conj z ∈ strip := by
  simpa only [strip,mem_ofPred_eq,conj_im,abs_neg] using hz

theorem strip_coordinate {x y : ℝ} (hy : |y| < 1/2) : (x:ℂ) + y*I ∈ strip := by
  simpa [strip] using hy

theorem strip_between {a b : ℝ} (ha : |a| < 1/2) (hb : |b| < 1/2)
    {y : ℝ} (hy : y ∈ uIcc a b) : |y| < 1/2 := by
  rw [abs_lt] at ha hb ⊢
  exact ⟨lt_of_lt_of_le (lt_min ha.1 hb.1) hy.1,lt_of_le_of_lt hy.2 (max_lt ha.2 hb.2)⟩

theorem strip_analytic_conj {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f strip) :
    AnalyticOnNhd ℂ (fun z => conj (f (conj z))) strip := by
  apply DifferentiableOn.analyticOnNhd _ strip_open
  intro z hz
  have hd := (hf _ (strip_conj hz)).differentiableAt.conj_conj
  rw [starRingEnd_self_apply] at hd
  exact hd.differentiableWithinAt

theorem strip_reflection {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f strip)
    (hu : ∀ t : ℚ, ‖f (t : ℝ)‖ = 1) :
    ∀ z ∈ strip, f z * conj (f (conj z)) = 1 := by
  have h := hf.mul (strip_analytic_conj hf)
  have he : EqOn (fun z => f z * conj (f (conj z))) (fun _ => 1) strip := by
    refine rational_identity h analyticOnNhd_const strip_open strip_preconnected (strip_real 0)
      fun r _ => ?_
    rw [conj_ofReal,mul_conj,normSq_eq_norm_sq,hu]
    norm_num
  exact fun _ hz => he hz

theorem strip_primitive_sub {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f strip)
    {z w : ℂ} (hz : z ∈ strip) (hw : w ∈ strip) :
    wedgeIntegral 0 w f - wedgeIntegral 0 z f = wedgeIntegral z w f := by
  have hi (a b : ℝ) : IntervalIntegrable (fun x : ℝ => f x) volume a b :=
    (hf.continuousOn.comp (by fun_prop : ContinuousOn (fun x : ℝ => (x:ℂ)) (uIcc a b))
      (fun x _ => strip_real x)).intervalIntegrable
  have hv (a b d : ℝ) (hb : |b| < 1/2) (hd : |d| < 1/2) :
      IntervalIntegrable (fun y : ℝ => f ((a:ℂ)+y*I)) volume b d := by
    exact (hf.continuousOn.comp (by fun_prop :
      ContinuousOn (fun y : ℝ => (a:ℂ)+y*I) (uIcc b d))
      (fun y hy => strip_coordinate (strip_between hb hd hy))).intervalIntegrable
  have hrec : Rectangle (z.re:ℂ) ((w.re:ℂ) + z.im * I) ⊆ strip := by
    refine Complex.Convex.rectangle_subset strip_convex (strip_real _) (strip_coordinate hz) ?_ ?_
    · apply strip_coordinate
      simpa using (show |z.im| < 1/2 from hz)
    · apply strip_coordinate
      simp
  have he := hf.isConservativeOn _ _ hrec
  have hH := intervalIntegral.integral_add_adjacent_intervals (hi 0 z.re) (hi _ w.re)
  have hV := congrArg (fun t => I • t) (intervalIntegral.integral_add_adjacent_intervals
    (hv w.re 0 z.im (by norm_num) hz) (hv w.re z.im w.im hz hw))
  simp only [wedgeIntegral, zero_im,zero_re,ofReal_zero,zero_mul,add_zero,ofReal_re,ofReal_im,
    add_re,add_im,mul_re,mul_im,I_im,I_re,mul_one,mul_zero,sub_zero,zero_add,
    intervalIntegral.integral_symm w.re z.re,intervalIntegral.integral_symm z.im 0,
    smul_neg,smul_add] at he hV hH ⊢
  rw [← hH,← hV]
  linear_combination he

theorem strip_primitive {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f strip)
    {z : ℂ} (hz : z ∈ strip) :
    HasDerivAt (fun w => wedgeIntegral 0 w f) (f z) z := by
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp strip_open z hz
  have hd := hf.mono hb
  have hh := hd.isConservativeOn.hasDerivAt_wedgeIntegral hd.continuousOn (mem_ball_self hr)
  refine (hh.add_const (wedgeIntegral 0 z f)).congr_of_eventuallyEq ?_
  filter_upwards [strip_open.mem_nhds hz] with w hw
  exact (sub_eq_iff_eq_add.mp (strip_primitive_sub hf hz hw))

end Kpz.Profile.Cut
