import Kpz.Profile.WaveOriginCoordinate

/-!
# Recovering a real angle and its derivative

The branch of the logarithm at zero fixes the angle for almost
every momentum. Differentiating the exponential determines its
derivative without any additional choice of branch.
-/

noncomputable section

open Complex Filter Topology Set MeasureTheory
open scoped InnerProductSpace

namespace Kpz.Profile.Cut.Origin

variable {f : ℂ → ℂ} {k ω : ℝ}

def phaseError (f : ℂ → ℂ) (k ω : ℝ) (t : ℝ) :=
  f t - Kpz.Setting.ph k 1 * exp ((t:ℂ) * ω * I)

def phaseErrorSlope (f : ℂ → ℂ) (k ω : ℝ) :=
  f 0 * (I * deriv (stripPhase f) 0) - Kpz.Setting.ph k 1 * ((ω:ℂ) * I)

theorem phaseError_derivative (hf : PhasePath f) (k ω : ℝ) :
    HasDerivAt (phaseError f k ω) (phaseErrorSlope f k ω) 0 := by
  have hg : HasDerivAt f (f 0 * (I * deriv (stripPhase f) 0)) 0 := by
    have h := (((hf.lift 0 strip_zero).differentiableAt.hasDerivAt.const_mul I).cexp)
    rw [hf.exponential 0 strip_zero] at h
    exact h.congr_of_eventuallyEq ((show ∀ᶠ z in 𝓝 (0:ℂ), z ∈ strip from strip_open.mem_nhds strip_zero).mono
      (fun z hz => (hf.exponential z hz).symm))
  have hh : HasDerivAt (fun z : ℂ => exp (z * ω * I)) ((ω:ℂ)*I) 0 := by
    simpa using (((hasDerivAt_id' (0:ℂ)).mul_const (ω:ℂ)).mul_const I).cexp
  have he := hg.sub (hh.const_mul (Kpz.Setting.ph k 1))
  have he' : HasDerivAt (fun z : ℂ => f z - Kpz.Setting.ph k 1 * exp (z*ω*I))
      (phaseErrorSlope f k ω) ((0:ℝ):ℂ) := by rw [Complex.ofReal_zero]; exact he
  exact he'.comp_ofReal

theorem phase_origin (hk : |k| < Real.pi) (h₀ : phaseError f k ω 0 = 0)
    (hd : phaseErrorSlope f k ω = 0) :
    stripPhase f 0 = ((-k:ℝ):ℂ) ∧ deriv (stripPhase f) 0 = (ω:ℂ) := by
  have he : f 0 = Kpz.Setting.ph k 1 := by simpa [phaseError] using sub_eq_zero.mp h₀
  have hh : Kpz.Setting.ph k 1 = exp (-(I*(k:ℂ))) := by simp [Kpz.Setting.ph]
  constructor
  · have hx : (-(I*(k:ℂ))).im = -k := by simp
    have h₁ : -Real.pi < (-(I*(k:ℂ))).im := hx ▸ (by linarith [(abs_lt.mp hk).2])
    have h₂ : (-(I*(k:ℂ))).im ≤ Real.pi := hx ▸ (by linarith [(abs_lt.mp hk).1])
    rw [stripPhase,stripLog_zero,he,hh,Complex.log_exp h₁ h₂,Complex.ofReal_neg]
    linear_combination (k:ℂ) * I_mul_I
  · rw [phaseErrorSlope,he,hh,← mul_sub,mul_eq_zero] at hd
    have h := sub_eq_zero.mp (hd.resolve_left (exp_ne_zero _))
    exact mul_left_cancel₀ I_ne_zero (h.trans (mul_comm _ _))

end Kpz.Profile.Cut.Origin
