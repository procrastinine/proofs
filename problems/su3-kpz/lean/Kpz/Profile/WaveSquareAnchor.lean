module

public import Kpz.Profile.WaveSquareCurvature
public import Kpz.Profile.WaveSquareAnalyticSample
public import Kpz.Profile.WaveSquareComparison
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Reading the physical curvature in the spectral coordinate

For each finite matrix product the trace tests the variance exactly.
The same test passes to a locally uniform limit on a neighborhood
of zero. Its change of variable gives the derivative used in the
square comparison.
-/

@[expose] public section

noncomputable section

open Filter Metric MeasureTheory Set
open scoped Topology

namespace Kpz.Profile.UniformColour.Certificate

namespace Angular

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}
  {W : Ω → ℂ → SquareMatrix n} {B : Ω → SquareMatrix n} {R : ℝ}

def probe (W : Ω → ℂ → SquareMatrix n) (z : ℂ) (ω : Ω) := Square.normalized (W ω z)

theorem MatrixInput.curvature (h : MatrixInput μ R B W) (hr : 0 < R)
    (ha : ∀ᵐ ω ∂μ, ∀ i j, AnalyticAt ℂ (fun z => W ω z i j) 0)
    (hb : Square.AnalyticSample μ (probe W) 0 1) :
    (iteratedDeriv 2 (fun z => ∫ ω, probe W z ω ∂μ) 0).re =
      -(R^2 * ((∫ ω, work (B ω) ∂μ) / n)) := by
  have hz : (0:ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  have hre := integral_re (hb.second_integrable hz)
  simp only [RCLike.re_to_complex] at hre
  rw [hb.second hz,← hre]
  have hi : (∫ ω, (iteratedDeriv 2 (fun t => probe W t ω) 0).re ∂μ) =
      ∫ ω, -(R^2 * work (B ω) / n) ∂μ := by
    apply integral_congr_ae
    filter_upwards [ha,h.analytic] with ω hω hω'
    exact hω'.curvature hr hω
  rw [hi,integral_neg,integral_div,integral_const_mul]
  ring

end Angular

namespace Square.Circle

variable {u x R : ℝ} {g : ℂ × ℂ → ℂ} {F : ℕ → ℂ → ℂ} {D : ℕ → ℝ} {d : ℝ}

def anchor (q R : ℝ) (g : ℂ × ℂ → ℂ) (z : ℂ) :=
  g (-(q:ℂ), -(q:ℂ) + (R*q:ℝ) * z)

private lemma affine_second {f : ℂ → ℂ} {c a : ℂ} (h : AnalyticAt ℂ f c) :
    iteratedDeriv 2 (fun z => f (c+a*z)) 0 = a^2 * iteratedDeriv 2 f c := by
  have hd z : HasDerivAt (fun z : ℂ => c + a*z) a z := by
    simpa using ((hasDerivAt_id' z).const_mul a).const_add c
  have hc : Tendsto (fun z : ℂ => c+a*z) (𝓝 0) (𝓝 c) := by
    simpa using (hd 0).continuousAt.tendsto
  have he : deriv (fun z => f (c+a*z)) =ᶠ[𝓝 0] fun z => deriv f (c+a*z)*a := by
    filter_upwards [hc.eventually h.eventually_analyticAt] with z hz
    exact (hz.differentiableAt.hasDerivAt.comp z (hd z)).deriv
  have hd' : HasDerivAt (deriv f) (deriv (deriv f) c) (c+a*0) := by
    simpa using h.deriv.differentiableAt.hasDerivAt
  simp only [show (2:ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_zero]
  rw [he.deriv_eq]
  refine (((hd'.comp (0:ℂ) (hd 0)).mul_const a).deriv).trans ?_
  ring

lemma anchor_second (hu : Geometry u x) (hg : DifferentiableOn ℂ g nonzero) (R : ℝ) :
    (iteratedDeriv 2 (anchor (scale u x) R g) 0).re =
      (R*scale u x)^2 * (iteratedDeriv 2 (fun b => g (-(scale u x:ℂ),b))
        (-(scale u x:ℂ))).re := by
  have hx := closedBall_mem_nhds (-(scale u x:ℂ)) (show 0 < u/64 from
    div_pos hu.positive (by norm_num))
  have hd := (physical_analytic hu hg).analyticAt hx
  have he := affine_second (a := ((R*scale u x:ℝ):ℂ)) hd
  unfold anchor
  rw [he,← Complex.ofReal_pow,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  ring

/-- The normalization of the spectral coordinate cancels against
the radius in the finite derivative identity. -/
theorem anchor_limit (hu : Geometry u x) (hg : DifferentiableOn ℂ g nonzero)
    (hr : 0 < R)
    (hf : ∀ᶠ j in atTop, DifferentiableOn ℂ (F j) (ball 0 1))
    (hc : TendstoLocallyUniformlyOn F (anchor (scale u x) R g) atTop (ball 0 1))
    (hm : ∀ᶠ j in atTop, (iteratedDeriv 2 (F j) 0).re = -(R^2 * D j))
    (hl : Tendsto D atTop (𝓝 d)) :
    u^2 * d = value u x g := by
  have hs : ∀ᶠ j in atTop, DifferentiableOn ℂ ((deriv ∘ F) j) (ball 0 1) := by
    filter_upwards [hf] with j hj
    exact (hj.analyticOnNhd isOpen_ball).deriv.differentiableOn
  have ht := ((hc.deriv hf isOpen_ball).deriv hs isOpen_ball).tendsto_at
    (mem_ball_self zero_lt_one)
  have hz : Tendsto (fun j => (iteratedDeriv 2 (F j) 0).re) atTop
      (𝓝 (iteratedDeriv 2 (anchor (scale u x) R g) 0).re) := by
    simp only [show (2:ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_zero]
    exact (Complex.continuous_re.tendsto _).comp ht
  have he := tendsto_nhds_unique (hz.congr' hm) (hl.const_mul (R^2)).neg
  rw [anchor_second hu hg] at he
  unfold value
  apply mul_left_cancel₀ (pow_ne_zero 2 hr.ne')
  linear_combination u^2 * he

end Square.Circle

end Kpz.Profile.UniformColour.Certificate
