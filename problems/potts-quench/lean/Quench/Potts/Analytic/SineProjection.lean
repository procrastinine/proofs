module

public import Quench.Potts.Analytic.SineRecovery
public import Mathlib.Analysis.Complex.Liouville

/-!
# Identifying the first harmonic by the value and derivative at zero
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Interpolation

open Real Set
open scoped ComplexConjugate

variable {a B T : ℝ} {z s : ℂ}

open Metric

variable {f : ℂ → ℂ} {M : ℝ}

def harmonic (p q : ℂ) (z : ℂ) := stripCos z * p + stripSin z * q

def principal (f : ℂ → ℂ) := harmonic (f 0) (deriv f 0 / π)

def error (f : ℂ → ℂ) (z : ℂ) := f z - principal f z

theorem harmonic_analytic (p q z : ℂ) : AnalyticAt ℂ (harmonic p q) z := by
  apply Differentiable.analyticAt
  unfold harmonic stripCos stripSin
  fun_prop

theorem principal_analytic (f : ℂ → ℂ) (z : ℂ) : AnalyticAt ℂ (principal f) z :=
  harmonic_analytic _ _ _

theorem harmonic_norm (p q z : ℂ) :
    ‖harmonic p q z‖ ≤ exp (π*|z.im|) * (‖p‖+‖q‖) := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (cos_norm _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (stripSin_norm _) (norm_nonneg _))

theorem sample_harmonic (p q : ℂ) :
    sample p q = harmonic (stripCos u*p - stripSin u*q) (stripSin u*p + stripCos u*q) := by
  funext z
  unfold sample stripCos stripSin harmonic
  rw [mul_sub,Complex.sin_sub,Complex.cos_sub]
  unfold stripCos stripSin
  ring

theorem harmonic_deriv (p q : ℂ) :
    HasDerivAt (harmonic p q) ((π:ℂ)*q) 0 := by
  have hc : HasDerivAt stripCos 0 0 := by
    have hd := (Complex.hasDerivAt_cos ((π:ℂ)*0)).comp (h := fun w => (π:ℂ)*w) 0
      ((hasDerivAt_id' (0:ℂ)).const_mul (π:ℂ))
    simp only [mul_zero,Complex.sin_zero,neg_zero,zero_mul] at hd
    exact hd
  have hs : HasDerivAt stripSin (π:ℂ) 0 := by simpa using stripSin_deriv 0
  have h := (hc.mul_const p).add (hs.mul_const q)
  rw [zero_mul,zero_add] at h
  exact h

theorem error_sub_harmonic (p q : ℂ) (hf : AnalyticAt ℂ f 0) :
    error (fun w => f w - harmonic p q w) = error f := by
  funext z
  have he := (hf.differentiableAt.hasDerivAt.sub (harmonic_deriv p q)).deriv
  change deriv (fun w => f w - harmonic p q w) 0 = _ at he
  unfold error principal
  rw [he]
  unfold harmonic
  simp only [cos_zero,stripSin_zero]
  field_simp
  ring

theorem error_sub_sample (p q : ℂ) (hf : AnalyticAt ℂ f 0) :
    error (fun w => f w - sample p q w) = error f := by
  rw [sample_harmonic,error_sub_harmonic _ _ hf]

theorem compact_zero (hb : 0 ≤ B) : (0:ℂ) ∈ compact B := by norm_num [compact];exact hb

theorem compact_ball (h₁ : z ∈ band) (h₂ : |z.im| + 1/16 ≤ B) :
    closedBall z (1/16) ⊆ compact B := by
  intro w hw
  rw [mem_closedBall,dist_eq_norm] at hw
  have hr := abs_le.mp ((Complex.abs_re_le_norm _).trans hw)
  have hi := abs_le.mp ((Complex.abs_im_le_norm _).trans hw)
  rw [Complex.sub_re] at hr
  rw [Complex.sub_im] at hi
  exact ⟨by linarith [h₁.1],by linarith [h₁.2],abs_le.mpr
    ⟨by linarith [neg_le_abs z.im],by linarith [le_abs_self z.im]⟩⟩

theorem compact_deriv (h₁ : z ∈ band) (h₂ : |z.im| + 1/16 ≤ B)
    (hf : AnalyticOnNhd ℂ f (compact B)) (hn : ∀ w ∈ compact B, ‖f w‖ ≤ M) (k : ℕ) :
    ‖iteratedDeriv k f z‖ ≤ k.factorial * M / (1/16:ℝ)^k := by
  apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k (by norm_num)
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by norm_num : (1/16:ℝ) ≠ 0)]
    exact hf.differentiableOn.mono (compact_ball h₁ h₂)
  · exact fun w hw => hn w (compact_ball h₁ h₂ (sphere_subset_closedBall hw))

theorem principal_norm (hb : 1/16 ≤ B)
    (hf : AnalyticOnNhd ℂ f (compact B)) (hn : ∀ w ∈ compact B, ‖f w‖ ≤ M) (hz : z ∈ compact B) :
    ‖principal f z‖ ≤ exp (π*B) * (9*M) := by
  have hh := hn _ (compact_zero (by linarith : 0 ≤ B))
  have hd := compact_deriv (band_of_left (z := 0) rfl) (by simpa using hb) hf hn 1
  rw [iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,one_mul,pow_one] at hd
  refine (harmonic_norm _ _ z).trans (mul_le_mul
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz.2.2 pi_pos.le)) ?_ (by positivity) (exp_pos _).le)
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos]
  have he : ‖deriv f 0‖/π ≤ 8*M := (div_le_iff₀ pi_pos).mpr (by
    nlinarith [two_le_pi,(norm_nonneg _).trans hh])
  linarith

theorem error_norm (hb : 1/16 ≤ B)
    (hf : AnalyticOnNhd ℂ f (compact B)) (hn : ∀ w ∈ compact B, ‖f w‖ ≤ M) (hz : z ∈ compact B) :
    ‖error f z‖ ≤ 10*M*exp (π*B) := by
  refine (norm_sub_le _ _).trans ?_
  have he : 1 ≤ exp (π*B) := one_le_exp_iff.mpr (mul_nonneg pi_pos.le (by linarith))
  have hm := (norm_nonneg _).trans (hn z hz)
  nlinarith [principal_norm hb hf hn hz,hn z hz]

theorem projection (hb : 1/16 ≤ B) (ht : B+1 ≤ T)
    (ha : AnalyticOnNhd ℂ f (compact B)) (H : ∀ a, |a| ≤ 1/8 → Bounds (weighted f T) a T M)
    (hz : z ∈ compact B) :
    ‖error f z‖ ≤ 160120*M*exp (π*B)^4 / exp (π*T)^3 := by
  let p := weighted f T u
  let q := weighted f T v
  rw [← error_sub_sample p q (ha _ (compact_zero (by linarith)))]
  refine (error_norm hb (fun w hw => (ha w hw).sub (sample_analytic p q w))
    (fun w hw => recover H hw ht) hz).trans_eq ?_
  ring

end Quench.Potts.Interpolation
end
