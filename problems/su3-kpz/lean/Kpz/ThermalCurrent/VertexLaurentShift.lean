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

def normalized (P : ScaledRow V α s h) (u x : ℝ) : Row α (Fin d) :=
  PowerSeries.mk (gateSeries P u x)

def numerator (P : ScaledRow V α s h) (u x : ℝ) : Row α (Fin d) :=
  Formal.quad ((x:ℂ) • slope P u) ((x:ℂ)^2 • base P u)

variable (P : ScaledRow V α s h) (u x : ℝ)

lemma normalized_coeff : coefficients (normalized P u x) = gateSeries P u x := by
  funext k
  exact PowerSeries.coeff_mk _ _

lemma remove_offset :
    normalized P u x * Formal.linear (((x:ℂ)*offset P u) • 1) = numerator P u x := by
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
  have h₃ : (y:ℂ)*(x*(2*(u:ℂ))) = ((w:ℂ)^2)⁻¹*(2*((u:ℂ)*s)*(w*y)) := by
    rw [← hwx]
    field_simp
  have h₄ : ((w:ℂ)^2)⁻¹*((w:ℂ)*y) = y*(w:ℂ)⁻¹ := by field_simp
  have h₅ : ((w:ℂ)^2)⁻¹*((w:ℂ)*y)^2 = (y:ℂ)^2 := by field_simp
  unfold Formal.atShift base slope
  rw [P.expand (u*s+w*y),P.expand (u*s)]
  push_cast
  linear_combination (norm := module) (h₂*((u:ℂ)*s)^2+h₃-h₅) • (1:PairM α (Fin d)) +
    ((y:ℂ)*h₁+h₂*((u:ℂ)*s)-h₄) • P.lin + h₂ • P.L 0

lemma spin_invariant (a : Fin N) : Commute (spin P) (pair (P.T a) (V.T a)) := by
  have he : spin P = (s:ℂ)⁻¹ • P.lin - ((s:ℂ)⁻¹ * P.c) • (1:PairM α (Fin d)) := by
    rw [linear_split]
    abel
  rw [he]
  exact ((P.lin_total a).smul_left _).sub_left ((Commute.one_left _).smul_left _)

lemma normalized_invariant (a : Fin N) (k : ℕ) :
    Commute (coeff k (normalized P u x)) (pair (P.T a) (V.T a)) := by
  rw [normalized,PowerSeries.coeff_mk]
  have he := spin_invariant P a
  match k with
  | 0 => exact Commute.one_left _
  | 1 => exact he.smul_left _
  | _+2 => exact (((P.symmetry _ a).smul_left _).sub_left (he.smul_left _)).smul_left _

end Laurent
end Kpz.ThermalCurrent
