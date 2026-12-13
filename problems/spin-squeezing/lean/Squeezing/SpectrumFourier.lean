module

public import Squeezing.SpectrumStein
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-!
# Testing charge fluctuations with a Fourier mode
-/

noncomputable section
namespace Squeezing.RotationSpectrum
open Filter
open scoped Topology

/-- Two real quadratures of a complex exponential. -/
structure Wave where
  f : ℝ → ℝ
  v : ℝ → ℝ
  df : ∀ x, HasDerivAt f (v x) x
  dv : ∀ x, HasDerivAt v (-f x) x
  bf : ∀ x, |f x| ≤ 1
  bv : ∀ x, |v x| ≤ 1
  lip : ∀ x y, |f x-f y| ≤ |x-y|

namespace Wave

def cosine : Wave where
  f := Real.cos
  v x := -Real.sin x
  df := Real.hasDerivAt_cos
  dv x := (Real.hasDerivAt_sin x).neg
  bf := Real.abs_cos_le_one
  bv x := by rw [abs_neg]; exact Real.abs_sin_le_one x
  lip := Real.abs_cos_sub_cos_le

def sine : Wave where
  f := Real.sin
  v := Real.cos
  df := Real.hasDerivAt_sin
  dv := Real.hasDerivAt_cos
  bf := Real.abs_sin_le_one
  bv := Real.abs_cos_le_one
  lip := Real.abs_sin_sub_sin_le

variable (w : Wave)

def probe (t q : ℝ) : ℝ := w.v (t*q)
def slope (t q : ℝ) : ℝ := -w.f (t*q)*t

theorem smooth {t T : ℝ} (ht : |t| ≤ T) : Test (w.probe t) (w.slope t) T where
  bounded _ := w.bv _
  diff q := (w.dv _).comp q ((hasDerivAt_id' q).const_mul t |>.congr_deriv (mul_one _))
  bound q := by
    rw [slope,abs_mul,abs_neg]
    exact (mul_le_of_le_one_left (abs_nonneg _) (w.bf _)).trans ht
  lip x y := by
    rw [slope,slope,←sub_mul,show -w.f (t*x) - -w.f (t*y) =
      -(w.f (t*x)-w.f (t*y)) by ring,abs_mul,abs_neg]
    apply (mul_le_mul_of_nonneg_right (w.lip _ _) (abs_nonneg _)).trans
    rw [←mul_sub,abs_mul,show |t| * |x-y| * |t| = |t|^2 * |x-y| by ring]
    gcongr

variable {r ε : ℝ} (g : Gibbs r ε)

def expectation (t : ℝ) := g.mean fun q => w.f (t*q)
def speed (t : ℝ) := g.mean fun q => w.v (t*q)*q
def residual (t : ℝ) := g.mean (w.slope t) - g.first (w.probe t)

theorem mode_deriv (t : ℝ) :
    HasDerivAt (w.expectation g) (w.speed g t) t := by
  unfold expectation speed Gibbs.mean
  refine HasDerivAt.fun_sum (A:=fun i x => g.p i * w.f (x*g.q i)) ?_
  intro i _
  exact ((w.df _).comp t (((hasDerivAt_id' t).mul_const (g.q i)).congr_deriv
    (one_mul _))).const_mul _

theorem ode (t : ℝ) : w.residual g t = -t*w.expectation g t - r*w.speed g t := by
  unfold residual expectation speed slope Gibbs.first Gibbs.mean probe
  simp only [Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl (fun _ _ => by ring)
  exact Finset.sum_congr rfl (fun _ _ => by ring)

def path (t x : ℝ) : ℝ :=
  Real.exp (((x*t)^2-t^2)/(2*r)) * w.expectation g (x*t)

def velocity (t x : ℝ) : ℝ :=
  -(t/r) * Real.exp (((x*t)^2-t^2)/(2*r)) * w.residual g (x*t)

theorem path_deriv (t x : ℝ) : HasDerivAt (w.path g t) (w.velocity g t x) x := by
  have hl := ((hasDerivAt_id' x).mul_const t).congr_deriv (one_mul _)
  have hh := (((hl.pow 2).sub_const (t^2)).div_const (2*r)).exp
  have hm := (w.mode_deriv g _).comp x hl
  apply (hh.mul hm).congr_deriv
  rw [velocity,ode]
  simp only [Function.comp_apply,Pi.pow_apply, show 2-1 = (1:ℕ) by decide, pow_one,Nat.cast_ofNat]
  have hr := g.scale
  field_simp
  ring

theorem increment (t : ℝ) :
    ∃ y : ℝ, |y| ≤ |t| ∧
     |w.expectation g t - Real.exp (-(t^2)/(2*r))*w.f 0| ≤ |t/r| * |w.residual g y| := by
  have hc := continuous_iff_continuousAt.mpr (fun x => (w.path_deriv g t x).continuousAt)
  obtain ⟨x,hx,hh⟩ := exists_hasDerivAt_eq_slope _ _ zero_lt_one hc.continuousOn
    (fun x _ => w.path_deriv g t x)
  have hu : |x*t| ≤ |t| := by
    rw [abs_mul,abs_of_pos hx.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hx.2.le
  have hv := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [sq_abs,sq_abs] at hv
  have hp : Real.exp (((x*t)^2-t^2)/(2*r)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hv) (mul_nonneg (by norm_num) g.scale.le))
  have hz : w.expectation g 0 = w.f 0 := by
    simp only [expectation,Gibbs.mean,zero_mul,← Finset.sum_mul,g.sum,one_mul]
  refine ⟨x*t,hu,?_⟩
  simp only [path,zero_mul,one_mul,sub_zero,div_one,sub_self,zero_div,Real.exp_zero,
    zero_pow (by decide : 2 ≠ 0),zero_sub,hz] at hh
  rw [←hh,velocity,abs_mul,abs_mul,abs_neg,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (abs_nonneg _) hp) (abs_nonneg _)

end Wave


namespace Ordered
variable {d : Scale} {r : ℝ} {g : ∀ n, Gibbs r (d.step n)}

theorem wave (h : Ordered d g) (hl : Line (fun n => (g n).law)) (w : Wave) (t : ℝ) :
    Tendsto (fun n => w.expectation (g n) t) atTop
      (𝓝 (Real.exp (-(t^2)/(2*r))*w.f 0)) := by
  choose y hy hb using fun n => w.increment (g n) t
  have hd : Tendsto (fun n => w.residual (g n) (y n)) atTop (𝓝 0) :=
    h.stein hl (fun n => w.smooth (hy n))
  have he : Tendsto (fun n => |t/r| * |w.residual (g n) (y n)|) atTop (𝓝 0) := by
    simpa using hd.abs.const_mul |t/r|
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [he.eventually_lt_const hε] with n hn
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hb n) hn

/-- The real and imaginary parts of the characteristic function tend to those
of a centered Gaussian of variance 1/r. -/
theorem gaussian (h : Ordered d g) (hl : Line (fun n => (g n).law)) (t : ℝ) :
    Tendsto (fun n => (g n).mean (fun q => Real.cos (t*q))) atTop
       (𝓝 (Real.exp (-(t^2)/(2*r)))) ∧
    Tendsto (fun n => (g n).mean (fun q => Real.sin (t*q))) atTop (𝓝 0) := by
  constructor
  · simpa only [Wave.expectation,Wave.cosine,Real.cos_zero,mul_one] using h.wave hl Wave.cosine t
  · simpa only [Wave.expectation,Wave.sine,Real.sin_zero,mul_zero] using h.wave hl Wave.sine t

end Ordered

end Squeezing.RotationSpectrum
