module

public import Squeezing.StarDetector

@[expose] public section

/-!
# Scaling the response and residual variance independently
-/

noncomputable section
namespace Squeezing.Star
open Filter
open scoped Topology

open ChainOperators Exchange SpinBath Mixed MixedNoise PairNoise
open scoped InnerProductSpace

def profile (r H F : ℝ) (L M : ℂ) :=
  r^2 + 6*(H+10*F)^2 + 120*F^2 +
   (L.re+M.re)^2+(L.im+M.im)^2+2*(M.re^2+M.im^2)

theorem profile_positive (H F : ℝ) (L M : ℂ) : 0 < profile 1 H F L M := by
  unfold profile
  positivity

/-- Two possibly different scales enter the cost. At resonance the
variance stays finite, while off resonance it may diverge. -/
theorem scaled_prediction {N : ℕ} {v : ℝ} (H F : ℝ) (L M : ℂ) :
    predicted N H F L M / v^2 =
    (v⁻¹)^2 + polynomialNoise N (H/v) (F/v) +
      transitionNoise N (L/(v:ℂ)) (M/(v:ℂ)) := by
  simp only [predicted,polynomialNoise,transitionNoise,Complex.div_ofReal_re,
    Complex.div_ofReal_im]
  simp only [div_eq_mul_inv,inv_pow]
  ring

variable {N : ℕ → ℕ} {σ : ∀ k, Op (N k)} {s H F ε m : ℕ → ℝ} {L M : ℕ → ℂ}

variable {a b f r : ℝ} {l p : ℂ} {v : ℕ → ℝ}

theorem prediction_limit
    (hn : Tendsto N atTop atTop)
    (hr : Tendsto (fun k => (v k)⁻¹) atTop (𝓝 r))
    (hb : Tendsto (fun k => H k/v k) atTop (𝓝 b))
    (hf : Tendsto (fun k => F k/v k) atTop (𝓝 f))
    (hl : Tendsto (fun k => L k/(v k:ℂ)) atTop (𝓝 l))
    (hp : Tendsto (fun k => M k/(v k:ℂ)) atTop (𝓝 p)) :
    Tendsto (fun k => predicted (N k) (H k) (F k) (L k) (M k)/v k^2)
      atTop (𝓝 (profile r b f l p)) := by
  have t₂ := limit_2.comp hn
  have t₃ := limit_3.comp hn
  have t₄ := limit_4.comp hn
  have t₅ := limit_5.comp hn
  have h₁ := (t₃.sub (t₂.pow 2)).mul (hb.pow 2)
  have h₂ := ((((t₄.sub (t₂.mul t₃)).const_mul 2).mul hb).mul hf)
  have h₃ := (t₅.sub (t₃.pow 2)).mul (hf.pow 2)
  have hlr := (Complex.continuous_re.tendsto l).comp hl
  have hli := (Complex.continuous_im.tendsto l).comp hl
  have hpr := (Complex.continuous_re.tendsto p).comp hp
  have hpi := (Complex.continuous_im.tendsto p).comp hp
  have h₄ := ((hlr.add hpr).pow 2).add ((hli.add hpi).pow 2)
  have h₅ := (t₂.sub_const 1).mul ((hpr.pow 2).add (hpi.pow 2))
  simp_rw [scaled_prediction]
  convert ((hr.pow 2).add ((h₁.add h₂).add h₃)).add (h₄.add h₅) using 2
  · rfl
  unfold profile
  ring

namespace Path

variable (h : Path σ s H F L M ε)
include h

theorem scaled_variance
    (hr : Tendsto (fun k => (v k)⁻¹) atTop (𝓝 r))
    (hb : Tendsto (fun k => H k/v k) atTop (𝓝 b))
    (hf : Tendsto (fun k => F k/v k) atTop (𝓝 f))
    (hl : Tendsto (fun k => L k/(v k:ℂ)) atTop (𝓝 l))
    (hp : Tendsto (fun k => M k/(v k:ℂ)) atTop (𝓝 p)) :
    Tendsto (fun k => spinDet (σ k)/v k^2) atTop (𝓝 (profile r b f l p)) := by
  have hu := h.variance.mul (prediction_limit h.size hr hb hf hl hp)
  rw [one_mul] at hu
  apply hu.congr'
  filter_upwards [h.centered] with k hk
  have ht := zero_lt_one.trans_le (predicted_ge hk.size (H k) (F k) (L k) (M k))
  exact div_mul_div_cancel₀ ht.ne'

theorem scaled_cross
    (hm : Tendsto m atTop atTop)
    (hs : Tendsto (fun k => s k/m k) atTop (𝓝 a))
    (hb : Tendsto (fun k => H k/m k) atTop (𝓝 b))
    (hf : Tendsto (fun k => F k/m k) atTop (𝓝 f)) :
    Tendsto (fun k => cross (σ k)/m k) atTop (𝓝 (a+(3*b+15*f))) := by
  have hu := (h.offset.div_atTop hm).add
    (hs.add (((limit_2.comp h.size).mul hb).add ((limit_3.comp h.size).mul hf)))
  rw [zero_add] at hu
  apply hu.congr'
  filter_upwards with k
  simp only [shift,Function.comp_apply]
  ring

theorem finite_variance
    (hb : Tendsto H atTop (𝓝 b)) (hf : Tendsto F atTop (𝓝 f))
    (hl : Tendsto L atTop (𝓝 l)) (hp : Tendsto M atTop (𝓝 p)) :
    Tendsto (fun k => spinDet (σ k)) atTop (𝓝 (profile 1 b f l p)) := by
  have hu := h.scaled_variance (v:=fun _ => 1) (r:=1) (b:=b) (f:=f) (l:=l) (p:=p)
    (by simp) (by simpa) (by simpa) (by simpa) (by simpa)
  simpa using hu

end Path

end Squeezing.Star
