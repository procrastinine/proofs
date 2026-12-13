module

public import Squeezing.GraphEnergyRadialWave

@[expose] public section

/-!
# A Gaussian energy law tested against bounded charge weights
-/

noncomputable section
namespace Squeezing.GraphEnergy.Radial
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open Conjecture Exchange CollectiveTraces QuarticThermal QuarticThermal.Distance
open scoped InnerProductSpace

variable {N : ℕ} {ι : Type} [Fintype ι]

open Gaussian (step step_pos step_normal step_le)
open MeanField Sharp
variable {P : Mat N} {u v c m L : ℝ}
  {b : OrthonormalBasis ι ℂ (Space N)} {g q : ι → ℝ} {f d : ℝ → ℝ → ℝ}

open HybridGibbs Mixed MixedNoise Velocity.Pointer
open Gaussian (radial radial_symm radialCost)
open Layer.Thermal (pressure Ordered)

open RotationSpectrum (Wave)
variable {α : ℝ → ℝ} {s t : ℝ}

def gaussian (u m t : ℝ) := Real.exp (-(t^2) * lengthVariance u m / 2)

def weightedMass (N : ℕ) (g q : ι → ℝ) (α : ℝ → ℝ) :=
  ∑ i, law g (-1) i * α (q i*step N)

def characteristic (N : ℕ) (u m : ℝ) (g q : ι → ℝ) (α : ℝ → ℝ) (t : ℝ) :=
  ∑ i, ((law g (-1) i * α (q i*step N):ℝ):ℂ) *
    Complex.exp (((t*yCoord N u m (g i):ℝ):ℂ)*Complex.I)

theorem real_part (N : ℕ) (u m : ℝ) (g q : ι → ℝ) (α : ℝ → ℝ) (t : ℝ) :
    (characteristic N u m g q α t).re = wave N u m g q Wave.cosine α t := by
  simp only [characteristic,Complex.re_sum,Complex.re_ofReal_mul,Complex.exp_ofReal_mul_I_re]
  rfl

theorem imag_part (N : ℕ) (u m : ℝ) (g q : ι → ℝ) (α : ℝ → ℝ) (t : ℝ) :
    (characteristic N u m g q α t).im = wave N u m g q Wave.sine α t := by
  simp only [characteristic,Complex.im_sum,Complex.im_ofReal_mul,Complex.exp_ofReal_mul_I_im]
  rfl

theorem wave_zero (N : ℕ) (u m : ℝ) (g q : ι → ℝ) (w : Wave) (α : ℝ → ℝ) :
    wave N u m g q w α 0 = weightedMass N g q α * w.f 0 := by
  simp only [wave,weightedMass,Finset.sum_mul,zero_mul]

variable [Nonempty ι]

theorem NormalEstimate.wave_bound {R : ℝ} (e : NormalEstimate P u v m c b g R)
    (hq : ∀ i, jz N (b i) = (q i:ℂ) • b i)
    (ha : ∀ z, |α z| ≤ 1) (w : Wave) (t : ℝ) :
    |wave N u m g q w α t - gaussian u m t * (weightedMass N g q α * w.f 0)| ≤
      |t| * (linearCost u v m c * (step N * R) * testCost t) := by
  have hm := e.phase
  obtain ⟨x,hx,hh⟩ := secant (interpolation_diff N u m g q w α t) zero_lt_one
  have ht : |x*t| ≤ |t| := by
    rw [abs_mul,abs_of_pos hx.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hx.2.le
  have hh' := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs,sq_abs] at hh'
  have hp : Real.exp (((x*t)^2-t^2)*lengthVariance u m/2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh') (variance_pos hm).le) (by norm_num))
  simp only [interpolation,zero_mul,one_mul,sub_zero,sub_self,zero_div,Real.exp_zero,
    zero_pow (by decide : 2 ≠ 0),zero_sub,wave_zero] at hh
  rw [gaussian,hh,abs_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (abs_nonneg _) hp) (abs_nonneg _)).trans ?_
  exact mul_le_mul_of_nonneg_left (e.normal hq (wave_test w ha ht))
    (abs_nonneg _)

def fourierCost (u v m c t : ℝ) := 2 * |t| * linearCost u v m c * testCost t

theorem NormalEstimate.fourier {R : ℝ} (e : NormalEstimate P u v m c b g R)
    (hq : ∀ i, jz N (b i) = (q i:ℂ) • b i)
    (ha : ∀ z, |α z| ≤ 1) (t : ℝ) :
    ‖characteristic N u m g q α t - ((gaussian u m t * weightedMass N g q α:ℝ):ℂ)‖ ≤
      fourierCost u v m c t * (step N * R) := by
  have hx := e.wave_bound hq ha Wave.cosine t
  have hy := e.wave_bound hq ha Wave.sine t
  rw [show Wave.cosine.f 0 = 1 from Real.cos_zero,mul_one] at hx
  rw [show Wave.sine.f 0 = 0 from Real.sin_zero,mul_zero,mul_zero,sub_zero] at hy
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero,
    real_part,imag_part,fourierCost]
  linarith only [hx,hy]

theorem fourier (h : Regular P 0) (hg : Gap P c) (hn : 0 < N) (hc : 0 < c)
    (hv : 0 ≤ v) (hj : v < u) (hm : Ordered u m)
    (he : ∀ i, coupling P u v (b i) = (g i:ℂ) • b i)
    (hq : ∀ i, jz N (b i) = (q i:ℂ) • b i)
    (ha : ∀ z, |α z| ≤ 1) (t : ℝ) :
    ‖characteristic N u m g q α t - ((gaussian u m t * weightedMass N g q α:ℝ):ℂ)‖ ≤
      fourierCost u v m c t * (step N * rate P) :=
  (normal_estimate h hg hn hc hv hj hm he).fourier hq ha t


end Squeezing.GraphEnergy.Radial
