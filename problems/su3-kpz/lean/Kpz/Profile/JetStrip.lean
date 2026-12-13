import Kpz.Profile.JetPoisson

/-!
# A contour in the strip of height one

To integrate a holomorphic function on the two edges, subtract
its value at the centre and divide by sinh πz. Both numerator
and denominator vanish at the origin. Cancelling that zero
lets us use Cauchy's theorem on the whole rectangle.
-/
noncomputable section

open Real Filter Set MeasureTheory

namespace Kpz.Profile.Cut.Jet
open Complex
open scoped Topology Interval

namespace Strip


def inside (z : ℂ) := |z.im| ≤ 1/2

def sh (z : ℂ) := Complex.sinh (π*z)

lemma sh_ne {z : ℂ} (hz : inside z) (hn : z ≠ 0) : sh z ≠ 0 := by
  intro h
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  obtain ⟨k,hk⟩ := Complex.sin_eq_zero_iff.mp
    (show Complex.sin (π*z*I) = 0 by rw [sin_mul_I,show Complex.sinh (π*z) = 0 from h, zero_mul])
  have h' : z*I = (k:ℂ) := by
    apply mul_left_cancel₀ hp
    rw [← mul_assoc,hk,mul_comm]
  have hk' := congrArg Complex.re h'
  simp only [mul_I_re, intCast_re] at hk'
  have hu : (-1:ℝ) < k ∧ (k:ℝ) < 1 := by
    rw [inside,abs_le] at hz
    constructor <;> linarith
  have hk0 : k = 0 := by
    have h0 : (-1:ℤ) < k ∧ k < 1 := by exact_mod_cast hu
    omega
  simp [hk0,hn] at h'

lemma sh_deriv : HasDerivAt sh (π:ℂ) 0 := by
  unfold sh
  simpa using ((hasDerivAt_id' (0:ℂ)).const_mul (π:ℂ)).csinh

lemma sh_analytic (z : ℂ) : AnalyticAt ℂ sh z := by
  unfold sh
  fun_prop

lemma dslope_ne {z : ℂ} (hz : inside z) : dslope sh 0 z ≠ 0 := by
  rcases eq_or_ne z 0 with rfl|hn
  · rw [dslope_same,sh_deriv.deriv]
    exact_mod_cast Real.pi_ne_zero
  · have h0 : sh 0 = 0 := by simp [sh]
    rw [dslope_of_ne _ hn,slope_def_field,h0,sub_zero,sub_zero]
    exact div_ne_zero (sh_ne hz hn) hn

def quot (f : ℂ → ℂ) (z : ℂ) := dslope f 0 z / dslope sh 0 z

variable {f : ℂ → ℂ}

lemma analytic {z : ℂ} (hz : inside z) (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (quot f) z :=
  (hf.dslope _).div ((sh_analytic z).dslope _) (dslope_ne hz)

lemma quot_eq (f : ℂ → ℂ) {z : ℂ} (hn : z ≠ 0) :
    quot f z = (f z - f 0) / sh z := by
  have h0 : sh 0 = 0 := by simp [sh]
  rw [quot,dslope_of_ne _ hn,dslope_of_ne _ hn,slope_def_field,slope_def_field,h0,
    sub_zero,sub_zero,div_div_div_cancel_right₀ hn]

def edge (x y : ℝ) : ℂ := x + y * I

@[simp] lemma edge_im (x y : ℝ) : (edge x y).im = y := by simp [edge]
@[simp] lemma edge_re (x y : ℝ) : (edge x y).re = x := by simp [edge]

lemma sh_pos (x : ℝ) : sh (edge x (1/2)) = ↑(Real.cosh (π*x)) * I := by
  rw [sh,edge, mul_add, ← mul_assoc, Complex.sinh_add, cosh_mul_I, sinh_mul_I]
  rw [show (π:ℂ) * ↑((1:ℝ)/2) = π/2 by push_cast; ring,Complex.cos_pi_div_two,
    Complex.sin_pi_div_two]
  simp

lemma sh_neg (x : ℝ) : sh (edge x (-1/2)) = -(↑(Real.cosh (π*x)) * I) := by
  have h : edge x (-1/2) = -edge (-x) (1/2) := by unfold edge; push_cast; ring
  rw [h,sh,mul_neg,Complex.sinh_neg,←sh,sh_pos,mul_neg,Real.cosh_neg]

def weighted (f : ℂ → ℂ) (y x : ℝ) := (strip x:ℂ) * (f (edge x y) - f 0)

theorem horizontal (f : ℂ → ℂ) (x : ℝ) :
    quot f (edge x (-1/2)) = 2*I * weighted f (-1/2) x ∧
    quot f (edge x (1/2)) = -(2*I) * weighted f (1/2) x := by
  have ha : edge x (1/2) ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    norm_num at this
  have hb : edge x (-1/2) ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    norm_num at this
  have hc : (↑(Real.cosh (π*x)):ℂ) ≠ 0 := by exact_mod_cast (Real.cosh_pos _).ne'
  rw [quot_eq _ hb,quot_eq _ ha,sh_neg,sh_pos]
  unfold weighted strip
  simp only [Complex.ofReal_inv,Complex.ofReal_mul, Complex.ofReal_ofNat]
  constructor <;> field_simp <;> ring_nf <;> simp [I_sq,sub_eq_add_neg]

theorem rectangle (hf : ∀ z, inside z → AnalyticAt ℂ f z) (r : ℝ) :
    (∫ x in -r..r, quot f (edge x (-1/2))) -
    (∫ x in -r..r, quot f (edge x (1/2))) +
    I * (∫ y in (-1/2:ℝ)..1/2, quot f (edge r y)) -
    I * (∫ y in (-1/2:ℝ)..1/2, quot f (edge (-r) y)) = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    (quot f) ⟨-r,-1/2⟩ ⟨r,1/2⟩ (by
      intro z hz
      have hi : inside z := by
        have h1 : z.im ∈ Set.uIcc (-1/2:ℝ) (1/2) := hz.2
        rw [uIcc_of_le (by norm_num),mem_Icc] at h1
        rw [inside,abs_le]
        exact ⟨by linarith [h1.1],h1.2⟩
      exact (analytic hi (hf z hi)).differentiableAt.differentiableWithinAt)
  exact h

end Strip
end Kpz.Profile.Cut.Jet
