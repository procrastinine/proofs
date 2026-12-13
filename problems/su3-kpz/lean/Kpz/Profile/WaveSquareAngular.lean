module

public import Kpz.Profile.WaveSquareCorrection
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# From the scalar fluctuation to the operator variance

Fix the first angle on the unit circle and write the second as its
translate by a complex increment. As a function of this increment,
the centred scalar kernel takes values in a space of square-integrable
random variables and vanishes at zero. The Schwarz lemma controls the
quotient by the chord near this zero. Its square has an integrable
majorant on the full circle.
-/

@[expose] public section

noncomputable section

open Real Set Metric MeasureTheory

namespace Kpz.Profile.UniformColour.Certificate.Square

def thickness (L : ℝ) := (10^4*L*log L)⁻¹

def scalarVariance (L n : ℝ) := 10^64*L^11*(log L)^3/n^2

namespace Angular

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {f : ℂ → H} {σ V t : ℝ}

/-- A centred random trace has squared norm at most V in a disk
about the origin and on the full real interval. -/
structure TraceBound (f : ℂ → H) (σ V : ℝ) : Prop where
  diagonal : f 0 = 0
  analytic : DifferentiableOn ℂ f (ball 0 σ)
  disk : ∀ z ∈ ball (0 : ℂ) σ, ‖f z‖^2 ≤ V
  circle : ∀ t : ℝ, |t| ≤ π → ‖f t‖^2 ≤ V

private lemma schwarz (h : TraceBound f σ V) (hs : 0 < σ) (hv : 0 ≤ V)
    (ht : |t| ≤ π) : ‖f t‖^2 * σ^2 ≤ V * t^2 := by
  rcases lt_or_ge |t| σ with hl|hl
  · have hm : MapsTo f (ball (0 : ℂ) σ) (closedBall (f 0) (√V)) := by
      intro z hz
      rw [mem_closedBall,h.diagonal,dist_zero_right]
      exact Real.le_sqrt_of_sq_le (h.disk z hz)
    have hb : (t:ℂ) ∈ ball (0:ℂ) σ := by simpa using hl
    have he := Complex.dist_le_div_mul_dist_of_mapsTo_ball h.analytic hm hb
    rw [h.diagonal,dist_zero_right,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,
      div_mul_eq_mul_div,le_div_iff₀ hs] at he
    simpa only [mul_pow,sq_abs,Real.sq_sqrt hv] using
      pow_le_pow_left₀ (by positivity) he 2
  · rw [← sq_abs t]
    exact mul_le_mul (h.circle t ht) (pow_le_pow_left₀ hs.le hl 2) (sq_nonneg _) hv

def energy (f : ℂ → H) (t : ℝ) : ℝ :=
  (2 * ‖f t‖ / ‖Complex.exp (Complex.I * t) - 1‖)^2

lemma chord (ht : |t| ≤ π) :
    4*t^2 ≤ π^2 * ‖Complex.exp (Complex.I * t) - 1‖^2 := by
  rw [Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num :
    (0:ℝ) < 2)]
  have ht' : |t/2| ≤ π/2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact div_le_div_of_nonneg_right ht (by norm_num)
  have he := Real.mul_abs_le_abs_sin ht'
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at he
  have hi : |t| ≤ π * |sin (t/2)| := by
    field_simp at he
    linarith only [he]
  have hf := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs] at hf
  linarith only [hf]

private lemma majorant (h : TraceBound f σ V) (hs : 0 < σ) (hv : 0 ≤ V)
    (ht : |t| ≤ π) : energy f t ≤ 2*π^2 * V * (σ^2+t^2)⁻¹ := by
  unfold energy
  by_cases he : ‖Complex.exp (Complex.I * t) - 1‖ = 0
  · rw [he,div_zero,zero_pow (by decide : 2 ≠ 0)]
    positivity
  rw [div_pow,← div_eq_mul_inv]
  apply (div_le_div_iff₀ (sq_pos_of_ne_zero he) (by positivity)).mpr
  linarith only [schwarz h hs hv ht,mul_le_mul_of_nonneg_right (h.circle t ht) (sq_nonneg t),
    mul_le_mul_of_nonneg_left (chord ht) hv]

private lemma integral_kernel (hs : 0 < σ) :
    ∫ t in Ioc (-π) π, (σ^2+t^2)⁻¹ ≤ σ⁻¹ * π := by
  rw [← intervalIntegral.integral_of_le (neg_le_self pi_pos.le),integral_inv_sq_add_sq hs.ne']
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [Real.arctan_lt_pi_div_two (π/σ),Real.neg_pi_div_two_lt_arctan (-π/σ)]

theorem integrated (h : TraceBound f σ V) (hs : 0 < σ) (hv : 0 ≤ V) :
    ∫ t in Ioc (-π) π, energy f t ≤ 2*π^2 * V * (σ⁻¹ * π) := by
  have hi : IntegrableOn (fun t : ℝ => (σ^2 + t^2)⁻¹) (Ioc (-π) π) :=
    (show Continuous (fun t : ℝ => (σ^2 + t^2)⁻¹) by
      apply Continuous.inv₀ (by fun_prop)
      intro t
      positivity).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  refine le_trans (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun t => sq_nonneg _) (hi.const_mul (2*π^2*V)) ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact majorant h hs hv (abs_le.mpr ⟨ht.1.le,ht.2⟩)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_kernel hs) (by positivity)

end Angular

end Kpz.Profile.UniformColour.Certificate.Square
