module

public import Quench.Thermal.ChiralSeries

/-!
# A positive transfer expansion for the normalized cylinder

The height shift is x and the angular frequency is the difference
of the two nonnegative integer levels. This determines the support
as well as the relative weights of the transfer lines.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped Real

namespace Quench.Thermal

open Complex
open scoped ComplexConjugate

def circlePoint (r θ : ℝ) := exp (-(r:ℂ) + θ*I)

def seriesMass (x : ℝ) (i : ℕ × ℕ) :=
  chiralCoeff x i.1 * chiralCoeff x i.2 / intensity x

variable {x r : ℝ}

theorem circlePoint_norm (hr : 0 < r) (θ : ℝ) : ‖circlePoint r θ‖ < 1 := by
  rw [circlePoint,norm_exp,Real.exp_lt_one_iff]
  simpa using hr

theorem circlePoint_conj (r θ : ℝ) :
    conj (circlePoint r θ) = exp (-(r:ℂ) + -(θ:ℂ)*I) := by
  simp [circlePoint,← exp_conj]

theorem circlePoint_square (r θ : ℝ) :
    ‖1-circlePoint r θ‖^2 = Real.exp (-r) * (2*(Real.cosh r - Real.cos θ)) := by
  apply Complex.ofReal_injective
  rw [← normSq_eq_norm_sq,← mul_conj,map_sub,map_one,circlePoint_conj,
    ofReal_mul,ofReal_exp,ofReal_neg,← denominator_real,← reduced, reduced_product]
  rfl

theorem seriesMass_pos (hx : 0 < x) (hx' : x < 1) (i : ℕ × ℕ) : 0 < seriesMass x i :=
  div_pos (mul_pos (chiralCoeff_pos hx _) (chiralCoeff_pos hx _)) (intensity_pos hx hx')

theorem seriesMass_factor (hx : 0 < x) (r θ : ℝ) (i : ℕ × ℕ) :
    (seriesMass x i:ℂ) * transferWave θ r (level (x/2) i) =
      (chiralTerm x (circlePoint r θ) i.1 * conj (chiralTerm x (circlePoint r θ) i.2)) *
        (↑(Real.exp (-x*r)):ℂ) / intensity x := by
  rw [seriesMass,transferWave,level_height (half_pos hx).le,
    chiralTerm,chiralTerm,map_mul,conj_ofReal,map_pow,circlePoint_conj,circlePoint,
    ← Complex.exp_nat_mul,← Complex.exp_nat_mul,ofReal_exp]
  have he : -(r:ℂ) * ↑((i.1:ℝ)+i.2+2*(x/2)) + θ*I*↑(level (x/2) i).2 =
      (i.1:ℂ) * (-(r:ℂ) + θ*I) + (i.2:ℂ) * (-(r:ℂ) + -(θ:ℂ)*I) + ↑(-x*r) := by
    unfold level
    push_cast
    ring
  rw [he,Complex.exp_add,Complex.exp_add]
  push_cast
  ring

theorem series_normalization (hr : 0 < r) (x θ : ℝ) :
    (‖1-circlePoint r θ‖^2)^(-x) * Real.exp (-x*r) / intensity x = normalized x r θ := by
  rw [circlePoint_square,Real.mul_rpow (Real.exp_pos _).le (cylinder_gap hr θ).le,
    ← Real.exp_mul,mul_right_comm,← Real.exp_add,
    show -r * -x + -x*r = 0 by ring,Real.exp_zero,one_mul]
  rfl

theorem transfer_series (hx : 0 < x) (hr : 0 < r) (θ : ℝ) :
    HasSum (fun i => (seriesMass x i:ℂ) * transferWave θ r (level (x/2) i))
      (↑(normalized x r θ):ℂ) := by
  have hs := ((chiral_square hx (circlePoint_norm hr θ)).mul_right
    ↑(Real.exp (-x*r))).div_const (intensity x)
  rw [← ofReal_mul,← ofReal_div,series_normalization hr] at hs
  exact hs.congr_fun (seriesMass_factor hx _ _)

end Quench.Thermal
end
