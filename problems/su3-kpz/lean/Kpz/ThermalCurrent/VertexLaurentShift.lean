import Kpz.ThermalCurrent.VertexLaurentInterpolate
import Kpz.Yangian.MixedLegs

/-!
# The normalized formal series of a single row

Rescale the spectral shift by a common factor w, and write x for the
width of this row divided by w. The scalar factor removed from the
quadratic has constant term one and affects no crossing.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Profile Kpz.ThermalRegister

namespace Laurent

variable {β γ δ : Type} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {t k : ℕ}

open Kpz.Yangian.Mixed
open PowerSeries (coeff)


abbrev Row (α γ : Type) := PowerSeries (PairM α γ)

def coefficients (F : Row α (Fin d)) : Series α d := fun k => coeff k F

def normalized (P : Quadratic V α s h) (u x : ℝ) : Row α (Fin d) :=
  PowerSeries.mk (gateSeries P u x)

def numerator (P : Quadratic V α s h) (u x : ℝ) : Row α (Fin d) :=
  Formal.quad ((x:ℂ) • slope P u) ((x:ℂ)^2 • base P u)

variable (P : Quadratic V α s h) (u x : ℝ)

lemma normalized_coeff : coefficients (normalized P u x) = gateSeries P u x := by
  funext k
  exact PowerSeries.coeff_mk _ _

lemma remove_offset :
    normalized P u x * Formal.linear (((x:ℂ)*offset s h u) • 1) = numerator P u x := by
  apply PowerSeries.ext
  intro k
  unfold normalized Formal.linear numerator
  rw [mul_add,mul_one,← mul_assoc,map_add]
  match k with
  | 0 =>
    rw [Formal.coeff_quad_zero,PowerSeries.coeff_zero_mul_X,PowerSeries.coeff_mk,
      gateSeries,add_zero]
  | 1 =>
    rw [Formal.coeff_quad_one,PowerSeries.coeff_succ_mul_X,PowerSeries.coeff_mul_C,
      PowerSeries.coeff_mk,PowerSeries.coeff_mk,gateSeries,gateSeries,one_mul,slope_split]
    module
  | 2 =>
    rw [Formal.coeff_quad_two,PowerSeries.coeff_succ_mul_X,PowerSeries.coeff_mul_C,
      PowerSeries.coeff_mk,PowerSeries.coeff_mk,gateSeries,gateSeries,
      Matrix.mul_smul,Matrix.mul_one]
    module
  | k+3 =>
    rw [Formal.coeff_quad_more,PowerSeries.coeff_succ_mul_X,PowerSeries.coeff_mul_C,
      PowerSeries.coeff_mk,PowerSeries.coeff_mk,gateSeries,gateSeries,
      Matrix.mul_smul,Matrix.mul_one,pow_succ _ (k+2),pow_succ _ k]
    module

lemma at_shift (hs : 1 ≤ s) {w : ℝ} (hx : w*x = s) (y : ℝ) :
    Formal.atShift ((x:ℂ) • slope P u) ((x:ℂ)^2 • base P u) y =
      ((w:ℂ)^2)⁻¹ • P.L (u*s+w*y) := by
  have hu : (s:ℂ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  have hwx : (w:ℂ)*x = s := by exact_mod_cast hx
  have hw := left_ne_zero_of_mul (hwx.trans_ne hu)
  have hxx := right_ne_zero_of_mul (hwx.trans_ne hu)
  have h₁ : (x:ℂ)*(s:ℂ)⁻¹ = (w:ℂ)⁻¹ := by rw [← hwx]; field_simp
  have h₂ : (x:ℂ)^2*((s:ℂ)^2)⁻¹ = ((w:ℂ)^2)⁻¹ := by
    rw [← inv_pow,← mul_pow,h₁,inv_pow]
  have h₃ : (x:ℂ) = (w:ℂ)⁻¹ * s := by rw [←hwx,inv_mul_cancel_left₀ hw]
  unfold Formal.atShift base slope
  rw [smul_smul _ _ (P.L _),h₂,smul_add (x:ℂ),smul_comm (x:ℂ) Complex.I]
  change _ + (y:ℂ) • (_ + Complex.I • ((x:ℂ) • ((s:ℂ)⁻¹ • P.W))) + _ = _
  rw [smul_smul _ _ P.W,h₁,h₃]
  simp only [Quadratic.L,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_natCast]
  have hsq : ((w:ℂ)^2)⁻¹ * (((u:ℂ)*s+w*y)^2) =
      ((w:ℂ)^2)⁻¹ * ((u:ℂ)*s)^2 + y*((w:ℂ)⁻¹*s)*(2*u) + (y:ℂ)^2 := by
    field_simp
    ring
  have hlin : ((w:ℂ)^2)⁻¹ * ((u:ℂ)*s+w*y) =
      ((w:ℂ)^2)⁻¹ * ((u:ℂ)*s) + y*(w:ℂ)⁻¹ := by
    field_simp
  simp only [add_smul,smul_add,smul_sub,smul_comm (((w:ℂ)^2)⁻¹) Complex.I,smul_smul]
  linear_combination (norm := module) -hsq • (1:PairM α (Fin d)) -
    (Complex.I*hlin) • P.W

lemma normalized_invariant (a : Fin N) (k : ℕ) :
    Commute (coeff k (normalized P u x)) (pair (P.T a) (V.T a)) := by
  rw [normalized,PowerSeries.coeff_mk]
  have he : Commute (spin P) (pair (P.T a) (V.T a)) :=
    ((Quadratic.coupling_total P.bracket a).smul_left _).smul_left _
  match k with
  | 0 => exact Commute.one_left _
  | 1 => exact he.smul_left _
  | _+2 => exact (((P.L_total _ a).smul_left _).sub_left (he.smul_left _)).smul_left _

end Laurent
end Kpz.ThermalCurrent
