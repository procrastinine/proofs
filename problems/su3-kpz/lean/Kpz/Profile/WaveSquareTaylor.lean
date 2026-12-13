module

public import Kpz.Profile.WaveSquareChebyshev
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Local Taylor approximation on a real slice

An analytic function bounded on the disk of radius two can be expanded
about any point slightly inside the real diameter. On an interval of radius
1/200 around the point the remainder has geometric decay. A Chebyshev
kernel evaluates the polynomial part using real-axis integrals.
-/

@[expose] public section

noncomputable section

open Real Set Metric MeasureTheory

namespace Kpz.Profile.UniformColour.Certificate.Square.Centre

variable {f : ℂ → ℂ} {M a : ℝ} {n : ℕ}

private def coeff (f : ℂ → ℂ) (k : ℕ) : ℂ :=
  (k.factorial:ℂ)⁻¹ * iteratedDeriv k f 0

private lemma taylor (hf : DifferentiableOn ℂ f (closedBall 0 100))
    {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    HasSum (fun k : ℕ => x^k • coeff f k) (f x) := by
  have hx' : (x:ℂ) ∈ ball (0:ℂ) 100 := by
    rw [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs]
    exact (abs_le.mpr hx).trans_lt (by norm_num)
  have hs := Complex.hasSum_taylorSeries_on_ball (hf.mono ball_subset_closedBall) hx'
  convert hs using 1
  funext k
  simp only [coeff,Complex.real_smul,Complex.ofReal_pow,smul_eq_mul,sub_zero]
  ring

private lemma coefficient_bound (hf : DifferentiableOn ℂ f (closedBall 0 100))
    (hm : ∀ z, ‖z‖ ≤ 100 → ‖f z‖ ≤ M) (k : ℕ) :
    ‖coeff f k‖ ≤ M * (1/100)^k := by
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k
    (by norm_num : (0:ℝ)<100) (hf.diffContOnCl_ball (subset_refl _))
    (fun z hz => hm z (by simpa only [mem_sphere,dist_zero_right] using
      (le_of_eq (show dist z 0 = 100 from hz))))
  rw [coeff,norm_mul,norm_inv,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq
  have hp : 0 < (k.factorial:ℝ) := by positivity
  rw [div_pow,one_pow]
  field_simp

private lemma approximation (hf : DifferentiableOn ℂ f (closedBall 0 100))
    (hM : 0 ≤ M) (hm : ∀ z, ‖z‖ ≤ 100 → ‖f z‖ ≤ M) (n : ℕ)
    {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) :
    ‖truncation (coeff f) n x‖ ≤ ‖f x‖ + 2*M*(1/100)^(2*n) := by
  have hs := (hasSum_nat_add_iff' (2*n)).mpr (taylor hf hx)
  have hg := (hasSum_geometric_of_lt_one
    (by norm_num : 0 ≤ (1:ℝ)/100) (by norm_num)).mul_left (M*(1/100)^(2*n))
  have he : ‖f x - truncation (coeff f) n x‖ ≤ M*(1/100)^(2*n) * (1-1/100)⁻¹ := by
    refine hs.norm_le_of_bounded hg ?_
    intro k
    rw [norm_smul,Real.norm_eq_abs,abs_pow]
    have hu : |x|^(k+2*n) ≤ 1 := pow_le_one₀ (abs_nonneg _) (abs_le.mpr hx)
    apply (mul_le_of_le_one_left (norm_nonneg _) hu).trans
    apply (coefficient_bound hf hm _).trans_eq
    rw [pow_add]; ring
  have hk := norm_sub_le (f x) (f x-truncation (coeff f) n x)
  rw [sub_sub_cancel] at hk
  apply hk.trans
  exact add_le_add le_rfl (he.trans (by
    linarith only [show 0 ≤ M*(1/100)^(2*n) by positivity]))

lemma interval_finite {R : ℝ} (hr : 1 ≤ R)
    (hf : DifferentiableOn ℂ f (closedBall 0 R)) :
    IntervalIntegrable (fun t : ℝ => ‖f t‖) volume (-1) 1 := by
  apply ContinuousOn.intervalIntegrable
  apply (hf.continuousOn.comp Complex.continuous_ofReal.continuousOn _).norm
  intro t ht
  rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at ht
  rw [mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs]
  exact (abs_le.mpr ht).trans hr

private lemma local_bound (hf : DifferentiableOn ℂ f (closedBall 0 100)) (hM : 0 ≤ M)
    (hm : ∀ z, ‖z‖ ≤ 100 → ‖f z‖ ≤ M) (hn : 0 < n) :
    π * ‖f 0‖ ≤ (2*n+1) * ((∫ x in (-1:ℝ)..1, ‖f x‖) + 4*M*(1/100)^(2*n)) := by
  have hc := estimate hn (coeff f)
  rw [show coeff f 0 = f 0 by simp [coeff]] at hc
  apply hc.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hi := interval_finite (by norm_num) hf
  have hg : Continuous (truncation (coeff f) n) := by unfold truncation; fun_prop
  apply (intervalIntegral.integral_mono_on (by norm_num : (-1:ℝ) ≤ 1)
    (hg.norm.intervalIntegrable _ _) (hi.add intervalIntegrable_const)
    (fun _ hx => approximation hf hM hm n hx)).trans_eq
  rw [intervalIntegral.integral_add hi intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul]
  ring

private lemma shifted (ha : |a| ≤ 0.995)
    (hf : DifferentiableOn ℂ f (closedBall 0 2)) :
    (∫ t in (-1:ℝ)..1, ‖f (a + (0.005:ℂ)*t)‖) ≤ 200 * ∫ t in (-1:ℝ)..1, ‖f t‖ := by
  have hm : (∫ t in a + 0.005*(-1:ℝ)..a + 0.005*1, ‖f t‖) ≤
      ∫ t in (-1:ℝ)..1, ‖f t‖ := by
    exact intervalIntegral.integral_mono_interval (by linarith only [(abs_le.mp ha).1])
      (by linarith) (by linarith only [(abs_le.mp ha).2])
      (Filter.Eventually.of_forall fun _ => norm_nonneg _) (interval_finite (by norm_num) hf)
  have hh := intervalIntegral.integral_comp_add_mul (a := (-1:ℝ)) (b := 1)
    (fun t : ℝ => ‖f t‖) (by norm_num : (0.005:ℝ) ≠ 0) a
  simp only [Complex.ofReal_add,Complex.ofReal_mul,smul_eq_mul,
    show ((0.005:ℝ):ℂ) = 0.005 by norm_num] at hh
  rw [hh,show (0.005:ℝ)⁻¹ = 200 by norm_num]
  exact mul_le_mul_of_nonneg_left hm (by norm_num)

/-- A one-dimensional estimate with an explicit truncation error. -/
theorem real_slice (ha : |a| ≤ 0.995)
    (hf : DifferentiableOn ℂ f (closedBall 0 2))
    (hM : 0 ≤ M) (hm : ∀ z, ‖z‖ ≤ 2 → ‖f z‖ ≤ M) (hn : 0 < n) :
    ‖f a‖ ≤ ((2*n+1)*100) * ((∫ t in (-1:ℝ)..1, ‖f t‖) + M*(1/100)^(2*n)) := by
  let g := fun z : ℂ => f (a+(0.005:ℂ)*z)
  have hh (z : ℂ) (hz : ‖z‖ ≤ 100) : ‖(a:ℂ)+(0.005:ℂ)*z‖ ≤ 2 := by
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,
      show ‖(0.005:ℂ)‖ = 0.005 by norm_num]
    linarith only [ha,hz]
  have hg : DifferentiableOn ℂ g (closedBall 0 100) := by
    refine hf.comp (show DifferentiableOn ℂ (fun z : ℂ => a+(0.005:ℂ)*z) (closedBall 0 100)
      by fun_prop) ?_
    intro z hz
    simp only [mem_closedBall,dist_zero_right] at hz ⊢
    exact hh z hz
  have he := local_bound hg hM (fun z hz => hm _ (hh z hz)) hn
  simp only [g,mul_zero,add_zero] at he
  have hs := shifted ha hf
  have hl := mul_le_mul_of_nonneg_right Real.pi_gt_three.le (norm_nonneg (f a))
  have hnn : 0 ≤ (2*n+1:ℝ) := by positivity
  have hp := mul_le_mul_of_nonneg_left hs hnn
  have hpos : 0 ≤ (2*n+1:ℝ)*M*(1/100)^(2*n) := by positivity
  linarith only [he,hl,hp,hpos,norm_nonneg (f a)]

end Kpz.Profile.UniformColour.Certificate.Square.Centre
