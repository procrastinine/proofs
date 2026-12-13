module

public import Squeezing.ExchangeStarCoefficients
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-!
# Transition amplitudes at integer return times

At a full period the leading transition vanishes, while its time
derivative and its second-order coefficient in the offset remain.
-/

noncomputable section
namespace Squeezing.ExchangeStar
open Complex (I)

def R₀ (u : ℝ) : ℂ :=
  (((1-Real.cos (Ω*u))/Ω : ℝ) : ℂ) - ((Real.sin (Ω*u)/Ω : ℝ) : ℂ)*I

def R₂ (u : ℝ) : ℂ :=
  ((2*u*Real.sin (Ω*u)/Ω^2 - 4*(1-Real.cos (Ω*u))/Ω^3 : ℝ) : ℂ)
    + ((Ω*B₃ u/2 : ℝ) : ℂ)*I

@[fun_prop] theorem R₀_continuous : Continuous R₀ := by unfold R₀; fun_prop

@[fun_prop] theorem R₂_continuous : Continuous R₂ := by unfold R₂; fun_prop

theorem R₀_exp (u : ℝ) : R₀ u = (1-Complex.exp (I*Ω*u))/Ω := by
  rw [R₀,show I*Ω*u = ((Ω*u:ℝ):ℂ)*I by push_cast; ring,Complex.exp_mul_I,
    ← Complex.ofReal_cos,← Complex.ofReal_sin]
  push_cast
  ring

theorem R₀_int (k : ℤ) : R₀ k = 0 := by simp [R₀,cos_int,sin_int]

theorem R₂_int (k : ℤ) : R₂ k = -6*I*k/(Ω:ℂ)^2 := by
  have ho : (Ω:ℂ) ≠ 0 := by exact_mod_cast omega_pos.ne'
  rw [R₂,cos_int,sin_int,B₃_int]
  push_cast
  field_simp
  ring

theorem R₀_one : R₀ 1 = 0 := by simpa using R₀_int 1

theorem R₂_one : R₂ 1 = -6*I/(Ω:ℂ)^2 := by simpa using R₂_int 1

theorem R₀_derivative (k : ℤ) : HasDerivAt R₀ (-I) (k : ℝ) := by
  have ht := (hasDerivAt_id' (k:ℝ)).const_mul Ω
  have hd := ((ht.cos.const_sub 1).div_const Ω).ofReal_comp.sub
    ((ht.sin.div_const Ω).ofReal_comp.mul_const I)
  simpa only [R₀,sin_int,cos_int,mul_one,one_mul,neg_zero,zero_mul,zero_div,div_self omega_pos.ne',
    Complex.ofReal_zero,Complex.ofReal_one,zero_sub] using! hd

theorem R₀_derivative_one : HasDerivAt R₀ (-I) 1 := by simpa using R₀_derivative 1

end Squeezing.ExchangeStar
