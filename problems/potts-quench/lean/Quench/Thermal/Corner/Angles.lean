module

public import Quench.Thermal.Corner.Kernel

/-!
# Phase of the power weight on the imaginary axis
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Thermal.Corner

open Complex Metric MeasureTheory
open scoped Real
open Potts.HarmonicBox

variable {δ ε s p u R c y : ℝ} {z : ℂ} {K : ℂ → ℂ} {H : ℝ → ℝ}

def cis (x : ℝ) := exp ((x:ℂ)*I)

theorem cis_add (a b : ℝ) : cis a * cis b = cis (a+b) := by
  rw [cis,cis,cis,ofReal_add,add_mul,exp_add]

theorem cis_re (a : ℝ) : (cis a).re = Real.cos a := by
  rw [cis,exp_ofReal_mul_I]
  simp only [add_re,ofReal_re,mul_re,I_re,ofReal_im,zero_mul,mul_zero,sub_zero,add_zero]

theorem cis_norm (a : ℝ) : ‖cis a‖ = 1 := by simp [cis]

theorem power_formula (z : ℂ) (s : ℝ) : z^(s:ℂ) = (↑(‖z‖^s) : ℂ) * cis (z.arg*s) := by
  rw [cpow_ofReal,cis,exp_ofReal_mul_I]

theorem first_factor (s : ℝ) (hy : 0 < y) :
    I * ((y:ℂ)*I)^4 * ((y:ℂ)*I)^((s-5:ℝ):ℂ) =
      (↑(y^(s-1)):ℂ) * cis (π/2*s) := by
  have h : ((y:ℂ)*I).arg = π/2 := arg_eq_pi_div_two_iff.mpr (by simpa using hy)
  have hx : cis (2*π+π/2) = I := by
    rw [← cis_add,cis,cis,ofReal_div,ofReal_mul,ofReal_ofNat,exp_two_pi_mul_I,
      exp_pi_div_two_mul_I,one_mul]
  have hs : I * ((y:ℂ)*I)^4 = (y:ℂ)^4 * cis (2*π+π/2) := by
    rw [hx,mul_pow,I_pow_four]
    ring
  have hr : y^(s-1) = y^4 * y^(s-5) := by
    rw [show s-1 = 4+(s-5) by ring,Real.rpow_add hy,Real.rpow_ofNat]
  rw [hs,power_formula,h,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos hy,
    mul_mul_mul_comm, cis_add,show 2*π+π/2+π/2*(s-5) = π/2*s by ring,hr,ofReal_mul,ofReal_pow]

theorem edge_formula (K : ℂ → ℂ) (hs : p ≤ s) (he : 0 < ε) (hy : 0 < y) :
    ∃ v ∈ Set.Icc p s, edge K 0 ε s p y =
      (↑(y^(s-1)*‖(y:ℂ)*I+ε‖^(p-s)) : ℂ) * (cis (π/2*v) * K (y*I)) := by
  let w := (y:ℂ)*I+ε
  have ha : 0 ≤ w.arg := arg_nonneg_iff.mpr (by simpa [w] using hy.le)
  have hb : w.arg ≤ π/2 := arg_le_pi_div_two_iff.mpr (.inl (by simpa [w] using he.le))
  have hp := Real.pi_pos
  let v := (π/2*s + w.arg*(p-s))/(π/2)
  have hv₁ : p ≤ v := (le_div_iff₀ (by positivity)).mpr
    (by nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hb) (sub_nonpos.mpr hs)])
  have hv₂ : v ≤ s := (div_le_iff₀ (by positivity)).mpr
    (by nlinarith [mul_nonpos_of_nonneg_of_nonpos ha (sub_nonpos.mpr hs)])
  have hv : π/2 * v = π/2*s + w.arg*(p-s) := mul_div_cancel₀ _ (by positivity)
  refine ⟨v,⟨hv₁,hv₂⟩,?_⟩
  rw [edge,test,kernel,ofReal_zero,zero_add,sub_zero,← mul_assoc,← mul_assoc,← mul_assoc,
    first_factor s hy,power_formula _ (p-s),hv,← cis_add,ofReal_mul]
  unfold w
  ring

end Quench.Thermal.Corner
end
