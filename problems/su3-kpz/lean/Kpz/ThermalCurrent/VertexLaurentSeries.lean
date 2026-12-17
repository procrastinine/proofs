import Kpz.ThermalCurrent.VertexLaurentQuadratic

/-!
# Reversed quadratics and coefficient identities at infinity

The parameter is the reciprocal of the spectral shift. Power series
let us multiply rows without choosing a truncation. Only the degree of
the final observable will determine the required coefficients.
-/

noncomputable section
set_option linter.unusedSectionVars false

namespace Kpz.ThermalCurrent.Laurent.Formal

open PowerSeries

variable {R S : Type*} [Ring R] [Ring S] {d z m : R} {f g : PowerSeries R}

def quad (d z : R) : PowerSeries R := 1 + (C d + C z * X) * X

def linear (m : R) : PowerSeries R := 1 + C m * X

lemma map_quad (F : R →+* S) :
    PowerSeries.map F (quad d z) = quad (F d) (F z) := by
  simp only [quad,map_add,map_one,map_mul,map_C,map_X]

lemma map_linear (F : R →+* S) :
    PowerSeries.map F (linear m) = linear (F m) := by
  simp only [linear,map_add,map_one,map_mul,map_C,map_X]

lemma coeff_quad_zero : coeff 0 (quad d z) = 1 := by
  rw [quad,map_add,coeff_zero_one,coeff_zero_mul_X,add_zero]

lemma coeff_quad_one : coeff 1 (quad d z) = d := by
  simp [quad,coeff_succ_mul_X,coeff_one]

lemma coeff_quad_two : coeff 2 (quad d z) = z := by
  simp [quad,coeff_succ_mul_X,coeff_one,coeff_C]

lemma coeff_quad_more (k : ℕ) : coeff (k+3) (quad d z) = 0 := by
  simp [quad,coeff_succ_mul_X,coeff_one]

lemma coeff_right_one : coeff 1 (f * quad d z) = coeff 1 f + coeff 0 f * d := by
  simp only [quad,mul_add,← mul_assoc,mul_one,map_add,coeff_succ_mul_X,coeff_zero_mul_X,
    coeff_mul_C,add_zero]

lemma coeff_right (k : ℕ) : coeff (k+2) (f * quad d z) =
    coeff (k+2) f + (coeff (k+1) f * d + coeff k f * z) := by
  simp only [quad,mul_add,← mul_assoc,mul_one,map_add,coeff_succ_mul_X,coeff_mul_C]

lemma coeff_left_one : coeff 1 (quad d z * f) = coeff 1 f + d * coeff 0 f := by
  simp only [quad,add_mul,mul_assoc,one_mul,map_add,coeff_C_mul,coeff_succ_X_mul,
    coeff_zero_X_mul,mul_zero,add_zero]

lemma coeff_left (k : ℕ) : coeff (k+2) (quad d z * f) =
    coeff (k+2) f + (d * coeff (k+1) f + z * coeff k f) := by
  simp only [quad,add_mul,mul_assoc,one_mul,map_add,coeff_C_mul,coeff_succ_X_mul]

lemma linear_cancel (h : f * linear m = g * linear m) : f = g := by
  ext k
  have q := congrArg (coeff k) h
  simp only [linear,mul_add,← mul_assoc,mul_one,map_add] at q
  induction k with
  | zero => simpa only [coeff_zero_mul_X,add_zero] using q
  | succ k ih =>
    rw [coeff_succ_mul_X,coeff_succ_mul_X,coeff_mul_C,coeff_mul_C] at q
    have he := ih (by
      have h' := congrArg (coeff k) h
      simpa only [linear,mul_add,← mul_assoc,mul_one,map_add] using h')
    rwa [he,add_left_inj] at q

lemma linear_central [Algebra ℂ R] (a : ℂ) :
    Commute (linear (a • 1)) f := by
  have hc : Commute (C (a • (1:R))) f := by
    apply PowerSeries.ext
    intro k
    rw [coeff_C_mul,coeff_mul_C,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
  exact (Commute.one_left _).add_left (hc.mul_left X_mul)

lemma remove_linear [Algebra ℂ R] (a : ℂ)
    (h : C m * (f * linear (a • 1)) * g = g * (f * linear (a • 1)) * C m) :
    C m * f * g = g * f * C m := by
  apply linear_cancel (m:=a • (1:R))
  simpa only [mul_assoc,(linear_central a).eq] using h

end Kpz.ThermalCurrent.Laurent.Formal
