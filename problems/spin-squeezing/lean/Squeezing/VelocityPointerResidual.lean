module

public import Squeezing.VelocityPointerWork
public import Squeezing.SpectrumOperator

@[expose] public section

/-!
# A finite-time regression estimate

One clipped cross moment controls the operator residual and the unweighted
tail of the transported charge at the same time. This argument needs no
weak convergence theorem for the charge distribution.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

open RotationSpectrum

variable {u k r ε : ℝ}

theorem sine_error (x : ℝ) : |Real.sin x - x| ≤ 2*x^2 := by
  rcases le_total |x| 1 with h|h
  · have he := abs_sub_le (Real.sin x) (x-x^3/6) x
    rw [sub_right_comm x,sub_self,zero_sub,abs_neg,abs_div,abs_pow,abs_of_pos
      (by norm_num : (0:ℝ)<6)] at he
    have h₁ : |x|^5 ≤ |x|^2 := pow_le_pow_of_le_one (abs_nonneg _) h (by decide)
    have h₂ : |x|^3 ≤ |x|^2 := pow_le_pow_of_le_one (abs_nonneg _) h (by decide)
    rw [sq_abs] at h₁ h₂
    linarith only [he,h₁,h₂,Real.sin_bound h,sq_nonneg x]
  exact (abs_sub _ _).trans (by nlinarith [Real.abs_sin_le_one x,sq_abs x])

def chord (u z : ℝ) := -Complex.I * (ChargeWave.phase (u*z)-1) / (u:ℂ)

theorem chord_re (u z : ℝ) : (chord u z).re = Real.sin (u*z)/u := by
  rw [chord,Complex.div_ofReal_re,neg_mul,Complex.neg_re,Complex.I_mul_re,neg_neg,
    Complex.sub_im,Complex.one_im,sub_zero,ChargeWave.phase,mul_comm Complex.I,
    Complex.exp_ofReal_mul_I_im]

theorem chord_norm (hu : 0 < u) (z : ℝ) :
    ‖chord u z‖^2 = z^2*Real.sinc (u*z/2)^2 := by
  rw [chord,norm_div,norm_mul,norm_neg,Complex.norm_I,one_mul,Complex.norm_real,
    Real.norm_eq_abs,div_pow,sq_abs,Magnet.chord_square]
  field_simp

theorem chord_dist (hu : 0 < u) (z : ℝ) :
    |(chord u z).re - z| ≤ 2*u*z^2 := by
  rw [chord_re,div_sub' hu.ne',abs_div,abs_of_pos hu,div_le_iff₀ hu]
  exact (sine_error _).trans_eq (by ring)

theorem chord_clip (hu : 0 < u) (hk : 0 ≤ k) (z q : ℝ) :
    ‖chord u z - (clip k q : ℂ)‖^2 + 2*(z*clip k q) ≤
      z^2*Real.sinc (u*z/2)^2 + (clip k q)^2 + (4*k*u)*z^2 := by
  have he : (z-(chord u z).re)*clip k q ≤ 2*u*z^2*k := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_sub_comm]
    exact mul_le_mul (chord_dist hu z) (abs_clip hk q) (abs_nonneg _) (by positivity)
  rw [Complex.sq_norm,Complex.normSq_sub,←Complex.sq_norm,chord_norm hu,←Complex.sq_norm,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.conj_ofReal,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  linarith only [he]

theorem clip_tail (hk : 0 ≤ k) (x : ℝ) : (clip k x)^2 + (x-clip k x)^2 ≤ x^2 := by
  rcases le_total |x| k with h|h
  · simp [clip_id h]
  rcases le_total x 0 with hx|hx
  · rw [abs_of_nonpos hx] at h
    rw [clip,max_eq_left (by linarith : x ≤ -k),min_eq_right (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left h hk]
  rw [abs_of_nonneg hx] at h
  rw [clip,min_eq_left (h.trans (le_max_right ..))]
  nlinarith [mul_le_mul_of_nonneg_left h hk]

def regression (s : Law) (k u : ℝ) :=
  s.avg fun i => ‖chord u (s.gap i) - (clip k (s.charge i):ℂ)‖^2

def tailMoment (g : Gibbs r ε) (k : ℝ) :=
  ∑ i, g.p i * (g.q i - clip k (g.q i))^2

theorem cap_with_tail (g : Gibbs r ε) (hk : 0 ≤ k) :
    g.law.capped k + r*tailMoment g k ≤ r*g.moment + (r*k^2)*g.defect := by
  rw [Law.capped,g.charge_avg (fun q => (clip k q)^2),tailMoment,Gibbs.moment,Gibbs.defect,
    Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) (abs_clip hk (g.q i)) 2
  rw [sq_abs] at h₁
  have h₂ := mul_le_mul (le_abs_self (g.row i-1)) h₁ (sq_nonneg _) (abs_nonneg _)
  have hp := mul_nonneg g.scale.le (g.prob i)
  linear_combination (r*g.p i)*h₂ + (r*g.p i)*clip_tail hk (g.q i)

theorem regression_bound (g : Gibbs r ε) (hu : 0 < u) (hk : 0 ≤ k) :
    regression g.law k u + r*tailMoment g k + 2*g.law.cross k ≤
      g.law.power u + (r*g.moment + r*k^2*g.defect) + (4*k*u)*g.law.total := by
  have h : regression g.law k u + 2*g.law.cross k ≤
      g.law.power u + g.law.capped k + (4*k*u)*g.law.total := by
    unfold regression Law.cross Law.power Law.capped Law.total
    rw [←Law.avg_mul,←Law.avg_add,←Law.avg_add,←Law.avg_mul,←Law.avg_add]
    exact g.law.avg_mono fun i => chord_clip hu hk _ _
  linarith only [h,cap_with_tail g hk]

end Squeezing.Velocity.Pointer
