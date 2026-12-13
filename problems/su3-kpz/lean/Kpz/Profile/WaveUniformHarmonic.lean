module

public import Mathlib.Algebra.Polynomial.Sequence
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.AbsMax

/-!
# Polynomial majorants on a semicircle

A polynomial in the cosine times the sine of the angle is the real
part of a holomorphic polynomial on the lower semicircle. Its first
sine coefficient recovers the inward normal derivative at the origin.
-/

@[expose] public section

noncomputable section

open Real Polynomial Polynomial.Chebyshev Set MeasureTheory
open scoped Polynomial

namespace Kpz.Profile.UniformColour.Certificate.Angular.Arc

def arc (θ : ℝ) : ℂ := Complex.exp (-(θ:ℂ)*Complex.I)

lemma arc_norm (θ : ℝ) : ‖arc θ‖ = 1 := by
  simp [arc,Complex.norm_exp]

lemma arc_parts (θ : ℝ) : (arc θ).re = cos θ ∧ (arc θ).im = -sin θ := by
  rw [arc,Complex.exp_mul_I]
  simp [← Complex.ofReal_cos,← Complex.ofReal_sin]

lemma arc_pow (θ : ℝ) (n : ℕ) : (arc θ)^n = arc (n*θ) := by
  simp only [arc,← Complex.exp_nat_mul,Complex.ofReal_mul,Complex.ofReal_natCast]
  congr 1
  ring

def coefficient (p : ℝ[X]) : ℝ :=
  2/π * ∫ θ in (0:ℝ)..π, p.eval (cos θ)*sin θ*sin θ

private lemma cos_integral (n : ℕ) :
    (∫ θ in (0:ℝ)..π, cos (((n:ℝ)+1)*θ)) = 0 := by
  rw [intervalIntegral.integral_comp_mul_left cos (by positivity),integral_cos,mul_zero,sin_zero]
  have hs := Real.sin_nat_mul_pi (n+1)
  push_cast at hs
  simp [hs]

private lemma nonfirst (n : ℕ) :
    (∫ θ in (0:ℝ)..π, sin (((n:ℝ)+2)*θ)*sin θ) = 0 := by
  let f := fun θ : ℝ => cos ((n+1:ℝ)*θ)
  let g := fun θ : ℝ => cos (((n+2:ℕ)+1:ℝ)*θ)
  have hs : (fun θ : ℝ => sin (((n:ℝ)+2)*θ)*sin θ) = fun θ => (f θ-g θ)/2 := by
    funext θ
    unfold f g
    push_cast
    rw [show (n+1:ℝ)*θ = (n+2:ℝ)*θ-θ by ring,
      show (n+2+1:ℝ)*θ = (n+2:ℝ)*θ+θ by ring,cos_add,cos_sub]
    ring
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  rw [hs,intervalIntegral.integral_div,
    intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
  unfold f g
  rw [cos_integral,cos_integral]
  norm_num

lemma coefficient_mode (n : ℕ) :
    coefficient (U ℝ n) = if n = 0 then 1 else 0 := by
  unfold coefficient
  simp only [U_real_cos,Int.cast_natCast]
  cases n with
  | zero =>
    simp only [Nat.cast_zero,zero_add,one_mul,← pow_two,integral_sin_sq,sin_zero,sin_pi]
    simp [Real.pi_ne_zero]
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero _),Nat.cast_succ,show (n:ℝ)+1+1 = n+2 by ring,nonfirst,mul_zero]

lemma coefficient_add (p q : ℝ[X]) : coefficient (p+q) = coefficient p + coefficient q := by
  have hi (r : ℝ[X]) : IntervalIntegrable (fun θ => r.eval (cos θ)*sin θ*sin θ) volume 0 π := by
    apply Continuous.intervalIntegrable
    exact (((r.continuous.comp continuous_cos).mul continuous_sin).mul continuous_sin)
  simp only [coefficient,eval_add,add_mul]
  rw [intervalIntegral.integral_add (hi p) (hi q),mul_add]

lemma coefficient_smul (a : ℝ) (p : ℝ[X]) : coefficient (a • p) = a * coefficient p := by
  simp only [coefficient,eval_smul,smul_eq_mul,mul_assoc,intervalIntegral.integral_const_mul]
  ring

def Lift (p : ℝ[X]) : Prop :=
  ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ F 0 = 0 ∧
    HasDerivAt F (Complex.I * coefficient p) 0 ∧
    (∀ x : ℝ, (F x).re = 0) ∧
    ∀ θ, (F (arc θ)).re = p.eval (cos θ)*sin θ

lemma lift_mode (n : ℕ) : Lift (U ℝ n) := by
  refine ⟨fun z => Complex.I*z^(n+1),by fun_prop,by simp,?_,?_,?_⟩
  · have h := ((hasDerivAt_id' (0:ℂ)).pow (n+1)).const_mul Complex.I
    rw [coefficient_mode]
    cases n <;> simpa using h
  · intro x
    dsimp only
    rw [← Complex.ofReal_pow,Complex.I_mul_re,Complex.ofReal_im,neg_zero]
  intro θ
  simp only [arc_pow,Complex.I_mul_re,(arc_parts _).2,neg_neg,U_real_cos,Int.cast_natCast,
    Nat.cast_add,Nat.cast_one]

lemma lift (p : ℝ[X]) : Lift p := by
  let seq : Polynomial.Sequence ℝ :=
    ⟨fun n => U ℝ n,fun n => degree_U_natCast ℝ n⟩
  have hs := seq.span (fun i => isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (seq.ne_zero i)))
  have hp : p ∈ Submodule.span ℝ (Set.range seq) := hs.symm ▸ Submodule.mem_top
  induction hp using Submodule.span_induction with
  | mem x h =>
    obtain ⟨n,rfl⟩ := h
    exact lift_mode n
  | zero =>
    refine ⟨fun _ => 0,differentiable_const _,rfl,?_,by simp,by simp⟩
    simpa [coefficient] using (hasDerivAt_const (0:ℂ) (0:ℂ))
  | add p q hp hq h₁ h₂ =>
    obtain ⟨F,hF,hF₀,hFD,hFx,hFy⟩ := h₁
    obtain ⟨G,hG,hG₀,hGD,hGx,hGy⟩ := h₂
    refine ⟨F+G,hF.add hG,by simp [hF₀,hG₀],?_,?_,?_⟩
    · rw [coefficient_add,Complex.ofReal_add,mul_add]
      exact hFD.add hGD
    · intro x; simp only [Pi.add_apply,Complex.add_re,hFx,hGx,add_zero]
    intro θ
    rw [Pi.add_apply,Complex.add_re,hFy,hGy,eval_add,add_mul]
  | smul a p hp h₁ =>
    obtain ⟨F,hF,hF₀,hFD,hFx,hFy⟩ := h₁
    refine ⟨fun z => a * F z,by fun_prop,by simp [hF₀],?_,?_,?_⟩
    · rw [coefficient_smul,Complex.ofReal_mul,mul_left_comm]
      exact hFD.const_mul _
    · intro x; simp [Complex.mul_re,hFx]
    intro θ
    simp [Complex.mul_re,hFy,eval_smul,mul_assoc]

end Kpz.Profile.UniformColour.Certificate.Angular.Arc
