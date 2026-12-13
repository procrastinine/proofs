module

public import Quench.Potts.Analytic.SineMean

/-!
# Recovering the first harmonic from two interior values
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Interpolation

open Real Set
open scoped ComplexConjugate

variable {a B T : ℝ} {z s : ℂ}

def u : ℂ := 1/4
def v : ℂ := 3/4

def sample (p q : ℂ) (s : ℂ) := stripCos (s-u)*p + stripSin (s-u)*q

variable {f : ℂ → ℂ} {M : ℝ}

theorem core_u (ha : |a| ≤ 1/8) (ht : 1 ≤ T) : Core a T 0 u := by
  obtain ⟨ha₁,ha₂⟩ := abs_le.mp ha
  constructor <;> norm_num [u] <;> linarith

theorem core_v (ha : |a| ≤ 1/8) (ht : 1 ≤ T) : Core a T 0 v := by
  obtain ⟨ha₁,ha₂⟩ := abs_le.mp ha
  constructor <;> norm_num [v] <;> linarith

@[simp] theorem sample_u (p q : ℂ) : sample p q u = p := by simp [sample]

@[simp] theorem vu : stripSin (v-u) = 1 := by
  rw [stripSin,show (π:ℂ)*(v-u) = π/2 by unfold u v;ring,Complex.sin_pi_div_two]

@[simp] theorem sample_v (p q : ℂ) : sample p q v = q := by
  rw [sample,stripCos,show (π:ℂ)*(v-u) = π/2 by unfold u v;ring,Complex.cos_pi_div_two,vu]
  ring

theorem sample_add (p q s : ℂ) : sample p q (s+1) = -sample p q s := by
  rw [sample,show s+1-u=s-u+1 by ring,cos_add,sin_add,sample]
  ring

theorem sample_analytic (p q s : ℂ) : AnalyticAt ℂ (sample p q) s :=
  ((cosine_analytic u s).mul analyticAt_const).add ((sine_analytic u s).mul analyticAt_const)

theorem sample_norm (p q s : ℂ) : ‖sample p q s‖ ≤ exp (π*|s.im|) * (‖p‖+‖q‖) := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,mul_add]
  have hh : (s-u).im = s.im := by simp [u]
  have h₁ := cos_norm (s-u)
  have h₂ := stripSin_norm (s-u)
  rw [hh] at h₁ h₂
  exact add_le_add (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
    (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))

def residual (f : ℂ → ℂ) (s : ℂ) := f s - sample (f u) (f v) s

def quotient (f : ℂ → ℂ) := divide (divide (residual f) u) v

theorem quotient_analytic (hf : AnalyticOnNhd ℂ f (slab a T)) (ha : |a| ≤ 1/8) (ht : 1 ≤ T) :
    AnalyticOnNhd ℂ (quotient f) (slab a T) :=
  divide_analytic (divide_analytic (fun w hw => (hf w hw).sub (sample_analytic _ _ w))
    (core_u ha ht)) (core_v ha ht)

theorem quotient_zero (f : ℂ → ℂ) : divide (residual f) u v = 0 := by
  rw [divide_value (by simp [residual]) (by simp)]
  simp [residual]

theorem quotient_value (ha : |a| ≤ 1/8) (ht : 1 ≤ T) (hs : Edge a T s) :
    quotient f s = residual f s * (stripSin (s-u))⁻¹ * (stripSin (s-v))⁻¹ := by
  rw [quotient,divide_value (quotient_zero f) ((core_v ha ht).ne hs),
    divide_value (by simp [residual]) ((core_u ha ht).ne hs),div_eq_mul_inv,div_eq_mul_inv]

theorem divide_recover (hf : f z = 0) (hz : Core a T B z) (hs : s ∈ slab a T) :
    divide f z s * stripSin (s-z) = f s := by
  by_cases he : s = z
  · rw [he];simp [hf]
  have hn := sin_ne ((hz.abs_sub hs).trans_lt (by norm_num)) (sub_ne_zero.mpr he)
  rw [divide_value hf hn,div_mul_cancel₀ _ hn]

theorem residual_recover (ha : |a| ≤ 1/8) (ht : 1 ≤ T) (hs : s ∈ slab a T) :
    residual f s = quotient f s * stripSin (s-v) * stripSin (s-u) := by
  rw [quotient,divide_recover (quotient_zero f) (core_v ha ht) hs,
    divide_recover (by simp [residual]) (core_u ha ht) hs]

theorem residual_add (f : ℂ → ℂ) (s : ℂ) :
    residual f s + residual f (s+1) = f s + f (s+1) := by
  rw [residual,residual,sample_add]
  ring

theorem quotient_add (ha : |a| ≤ 1/8) (ht : 1 ≤ T) (hs : s ∈ slab a T) (hx : s.re = a) :
    quotient f s + quotient f (s+1) =
      (f s+f (s+1)) * (stripSin (s-u))⁻¹ * (stripSin (s-v))⁻¹ := by
  have he : Edge a T (s+1) := by
    refine ⟨?_,.inr (.inl (by simp [hx]))⟩
    simp [slab,HarmonicBox.box,hx]
    exact hs.2.2
  rw [quotient_value ha ht ⟨hs,.inl hx⟩,quotient_value ha ht he,← residual_add,
    show s+1-u = s-u+1 by ring,show s+1-v = s-v+1 by ring,sin_add,sin_add,inv_neg,inv_neg]
  ring

end Quench.Potts.Interpolation
end
