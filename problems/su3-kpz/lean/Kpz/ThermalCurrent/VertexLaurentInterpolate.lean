import Kpz.ThermalCurrent.VertexLaurentSeries

/-!
# From real spectral shifts to a formal crossing

The commutator of two monic quadratics with an intertwiner has degree
at most three. Interpolation at four points suffices, even when the
coefficients do not commute.
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace Kpz.ThermalCurrent.Laurent.Formal

open PowerSeries

variable {R S : Type*} [Ring R] [Ring S] {d z m : R} {f g : PowerSeries R}


variable [Algebra ℂ R] {p q : R}

private lemma cubic {A B C D : R}
    (h : ∀ y : ℝ, D + (y:ℂ) • C + (y:ℂ)^2 • B + (y:ℂ)^3 • A = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 := by
  have e₀ := h 0
  have e₁ := h 1
  have e₂ := h 2
  have e₃ := h (-1)
  push_cast at e₀ e₁ e₂ e₃
  have hA : A = 0 := by
    linear_combination (norm := module) (1/6:ℂ) • (e₂ - 3 • e₁ + 3 • e₀ - e₃)
  refine ⟨hA,?_,?_,?_⟩
  · linear_combination (norm := module) (1/2:ℂ) • (e₁ + e₃ - 2 • e₀)
  · linear_combination (norm := module) (1/2:ℂ) • (e₁ - e₃) - hA
  · linear_combination (norm := module) e₀

def atShift (p q : R) (y : ℝ) := q + (y:ℂ) • p + (y:ℂ)^2 • (1:R)

set_option maxHeartbeats 750000 in
lemma interpolate (h : ∀ y, m * atShift p q y * atShift d z y =
    atShift d z y * atShift p q y * m) :
    C m * quad p q * quad d z = quad d z * quad p q * C m := by
  have hc (y : ℝ) :
      (m*(q*z) - (z*q)*m) +
      (y:ℂ) • (m*(q*d + p*z) - (d*q + z*p)*m) +
      (y:ℂ)^2 • (m*(q+(p*d+z)) - (q+(d*p+z))*m) +
      (y:ℂ)^3 • (m*(p+d) - (p+d)*m) = 0 := by
    have hy := h y
    simp only [atShift,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,mul_assoc] at hy
    simp only [mul_add,add_mul,mul_assoc]
    linear_combination (norm := module) hy
  obtain ⟨a,b,c,e⟩ := cubic hc
  rw [mul_assoc]
  apply PowerSeries.ext
  intro k
  rw [coeff_C_mul,coeff_mul_C]
  match k with
  | 0 =>
    simp only [coeff_zero_eq_constantCoeff_apply,map_mul,quad,map_one,map_add,
      constantCoeff_X,mul_zero,add_zero,mul_one,one_mul]
  | 1 =>
    rw [coeff_right_one,coeff_left_one,coeff_quad_one,coeff_quad_zero,one_mul,mul_one]
    exact sub_eq_zero.mp a
  | 2 =>
    rw [coeff_right 0,coeff_left 0,coeff_quad_two,coeff_quad_one,coeff_quad_zero,one_mul,mul_one]
    exact sub_eq_zero.mp b
  | 3 =>
    rw [coeff_right 1,coeff_left 1,coeff_quad_more 0,coeff_quad_two,coeff_quad_one,zero_add,zero_add]
    exact sub_eq_zero.mp c
  | 4 =>
    rw [coeff_right 2,coeff_left 2,coeff_quad_more 1,coeff_quad_more 0,coeff_quad_two,
      zero_mul,mul_zero,zero_add,zero_add,zero_add,zero_add]
    exact sub_eq_zero.mp e
  | j+5 =>
    rw [coeff_right (j+3),coeff_left (j+3),coeff_quad_more j,
      coeff_quad_more (j+1),coeff_quad_more (j+2)]
    simp

section

variable {b : R}

def twist (m b x : R) := m * x * b

omit [Algebra ℂ R] in
lemma twist_mul (hb : b * m = 1) (x y : R) :
    twist m b (x*y) = twist m b x * twist m b y := by
  unfold twist
  simp only [← mul_assoc]
  rw [mul_assoc _ b m,hb,mul_one]

omit [Algebra ℂ R] in
lemma twist_add (x y : R) : twist m b (x+y) = twist m b x + twist m b y := by
  simp only [twist,mul_add,add_mul]

omit [Algebra ℂ R] in
lemma coeff_twist (h : C m * f * quad d z = quad d z * f * C m) (hm : m*b = 1) (k : ℕ) :
    twist m b (coeff k (f * quad d z)) = coeff k (quad d z * f) := by
  rw [mul_assoc] at h
  have he := congrArg (coeff k) h
  rw [coeff_C_mul,coeff_mul_C] at he
  rw [twist,he,mul_assoc,hm,mul_one]

omit [Algebra ℂ R] in
lemma twist_first (h : C m * f * quad d z = quad d z * f * C m) (hm : m*b = 1)
    (hf : coeff 0 f = 1) :
    twist m b d - d = coeff 1 f - twist m b (coeff 1 f) := by
  have he := coeff_twist h hm 1
  rw [coeff_right_one,coeff_left_one,hf,one_mul,mul_one,twist_add] at he
  linear_combination (norm := abel) he

omit [Algebra ℂ R] in
lemma twist_second (h : C m * f * quad d z = quad d z * f * C m) (hm : m*b = 1)
    (hb : b*m = 1) (hf : coeff 0 f = 1) :
    twist m b z - z = d * coeff 1 f + coeff 2 f -
      twist m b (coeff 1 f) * twist m b d - twist m b (coeff 2 f) := by
  have he := coeff_twist h hm 2
  rw [coeff_right 0,coeff_left 0,hf,one_mul,mul_one,twist_add,twist_add,
    twist_mul hb] at he
  linear_combination (norm := abel) he

omit [Algebra ℂ R] in
lemma twist_step (h : C m * f * quad d z = quad d z * f * C m) (hm : m*b = 1)
    (hb : b*m = 1) (k : ℕ) :
    twist m b (coeff k f) * twist m b z +
      twist m b (coeff (k+1) f) * twist m b d + twist m b (coeff (k+2) f) =
    z * coeff k f + d * coeff (k+1) f + coeff (k+2) f := by
  have he := coeff_twist h hm (k+2)
  rw [coeff_right k,coeff_left k,twist_add,twist_add,twist_mul hb,twist_mul hb] at he
  linear_combination (norm := abel) he

end

end Kpz.ThermalCurrent.Laurent.Formal
