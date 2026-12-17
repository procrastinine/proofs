import Kpz.ThermalRegister.CurrentUniform

/-!
# The reciprocal rapidity path for a quadratic vertex

At t = 0 this path starts at the identity. At any positive t its
rapidity is s/t. The normalization is smooth through the origin.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent.Quadratic



variable {α τ : Type} [Fintype α] [DecidableEq α] [Fintype τ] [DecidableEq τ]
    {N d s n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}
    (P : Quadratic V α s h)
variable {t : ℝ}

def shiftRatio (s : ℕ) (h : ℝ) := c s h / (s:ℝ)^2

def arcSquare (s : ℕ) (h t : ℝ) :=
  1 + 2 * shiftRatio s h * t^2 +
    (((width s h)^2 - (h/6)^2)^2 / (16*(s:ℝ)^4)) * t^4

def arcScale (s : ℕ) (h t : ℝ) := (Real.sqrt (arcSquare s h t))⁻¹

def arcLinear := Complex.I • P.scaled false

def arcQuadratic := P.even - Complex.I • P.scaled true

def arcPolynomial (t : ℝ) :=
  1 + (t:ℂ) • P.arcLinear + (t:ℂ)^2 • P.arcQuadratic

def arc (t : ℝ) := (arcScale s h t:ℂ) • P.arcPolynomial t

lemma shiftRatio_nonneg (s : ℕ) (h : ℝ) : 0 ≤ shiftRatio s h := by
  unfold shiftRatio c; positivity

lemma shiftRatio_le (hs : 1 ≤ s) (hh : 0 < h) : shiftRatio s h ≤ size h := by
  have hn : 0 < (s:ℝ) := by exact_mod_cast hs
  exact (div_le_iff₀ (by positivity : 0 < (s:ℝ)^2)).mpr
    (Kpz.ThermalRegister.Response.c_le hh hs)

lemma arcSquare_one (s : ℕ) (h t : ℝ) : 1 ≤ arcSquare s h t := by
  have hc := shiftRatio_nonneg s h
  unfold arcSquare
  exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)

lemma arcScale_pos (s : ℕ) (h t : ℝ) : 0 < arcScale s h t :=
  inv_pos.mpr (Real.sqrt_pos.mpr (zero_lt_one.trans_le (arcSquare_one s h t)))

lemma arcScale_le (s : ℕ) (h t : ℝ) : arcScale s h t ≤ 1 := by
  apply inv_le_one_of_one_le₀
  exact Real.one_le_sqrt.mpr (arcSquare_one s h t)

lemma arcScale_cont (s : ℕ) (h : ℝ) :
    Differentiable ℝ (fun t => (arcScale s h t:ℂ)) := by
  apply Complex.ofRealCLM.differentiable.comp
  have ht : ∀ x, 0 < arcSquare s h x := fun x => zero_lt_one.trans_le (arcSquare_one ..)
  exact ((show Differentiable ℝ (arcSquare s h) by unfold arcSquare; fun_prop).sqrt
    (fun x => (ht x).ne')).inv (fun x => (Real.sqrt_pos.mpr (ht x)).ne')

lemma arc_zero : P.arc 0 = 1 := by simp [arc,arcScale,arcSquare,arcPolynomial]

lemma arcScale_identity (hs : 1 ≤ s) (hh : 0 < h) (ht : t ≠ 0) :
    arcScale s h t = ((s:ℝ)/t)^2 * (r s h (s/t))⁻¹ := by
  have hn : (s:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hs
  have he : arcSquare s h t * ((s:ℝ)/t)^4 = (r s h (s/t))^2 := by
    rw [arcSquare,shiftRatio,r_sq]
    field_simp
  have hh' : Real.sqrt (arcSquare s h t) * ((s:ℝ)/t)^2 = r s h (s/t) := by
    refine (sq_eq_sq₀ (by positivity) (r_pos s hh _).le).mp ?_
    rw [mul_pow,Real.sq_sqrt (zero_le_one.trans (arcSquare_one s h t)),← pow_mul]
    exact he
  rw [arcScale,← hh',mul_inv]
  field_simp

lemma arcPolynomial_eq (hs : 1 ≤ s) (ht : t ≠ 0) :
    ((s:ℂ)/(t:ℂ))^2 • P.arcPolynomial t = P.L (s/t) := by
  have hn : (s:ℂ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hs
  have ht' := Complex.ofReal_ne_zero.mpr ht
  have h₁ : ((s:ℂ)/t)^2 * (t * (s:ℂ)⁻¹) = (s:ℂ)/t := by field_simp
  have h₂ : ((s:ℂ)/t)^2 * ((t:ℂ)^2 * ((s:ℂ)^2)⁻¹) = 1 := by field_simp
  rw [arcPolynomial,arcLinear,arcQuadratic,smul_add,smul_add,
    smul_comm _ Complex.I,smul_sub,smul_comm ((t:ℂ)^2) Complex.I,
    smul_sub,smul_comm _ Complex.I,smul_comm _ Complex.I]
  simp only [scaled,even,Bool.false_eq_true,ite_false,ite_true,smul_smul,h₁,h₂,
    L,Complex.ofReal_div,Complex.ofReal_natCast,one_smul,C]
  module

lemma arc_eq (hs : 1 ≤ s) (ht : t ≠ 0) : P.arc t = (P.gate (s/t)).R := by
  rw [arc,arcScale_identity hs P.pos ht,gate,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_inv,mul_comm,← smul_smul,
    P.arcPolynomial_eq hs ht]

theorem arc_unit (hs : 1 ≤ s) (t : ℝ) : (P.arc t)ᴴ * P.arc t = 1 := by
  by_cases ht : t = 0
  · simp [ht,arc_zero]
  rw [P.arc_eq hs ht]
  exact (P.gate _).unit_left

theorem arc_unit' (hs : 1 ≤ s) (t : ℝ) : P.arc t * (P.arc t)ᴴ = 1 :=
  mul_eq_one_comm.mp (P.arc_unit hs t)

end Kpz.ThermalCurrent.Quadratic

