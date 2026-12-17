import Kpz.ThermalRegister.GateArc

/-!
# The infinitesimal generator of the quadratic path

Taking the skew-adjoint part cancels the derivative of the scalar
normalization. The only terms besides the two linear couplings are
their commutator and the cube of the first one.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalTransport.Auxiliary
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalCurrent.Quadratic



variable {α τ : Type} [Fintype α] [DecidableEq α] [Fintype τ] [DecidableEq τ]
    {N d s n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}
    (P : Quadratic V α s h)

def arcTangent (t : ℝ) := P.arcLinear + (2*t:ℂ) • P.arcQuadratic

def generator (t : ℝ) :=
  (-(t:ℂ)^2/2) • adM (P.scaled false) (P.scaled true) +
    Complex.I • ((1 - (t:ℂ)^2 * shiftRatio s h) • P.scaled false -
      (2*t:ℂ) • P.scaled true +
      ((t:ℂ)^2/2) • (P.scaled false * (P.scaled false * P.scaled false)))

def velocity (t : ℝ) := (arcScale s h t:ℂ)^2 • P.generator t

lemma arcPolynomial_deriv (t : ℝ) :
    HasDerivAt P.arcPolynomial (P.arcTangent t) t := by
  have ht : HasDerivAt (fun u : ℝ => (u:ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
  simpa only [arcPolynomial,arcTangent,one_smul,one_mul,mul_one,Nat.cast_ofNat,
    Nat.reduceSub,pow_one] using! ((ht.smul_const P.arcLinear).const_add 1).add
      ((ht.pow 2).smul_const P.arcQuadratic)

lemma arc_skew (t : ℝ) :
    (P.arcPolynomial t)ᴴ * P.arcTangent t - (P.arcTangent t)ᴴ * P.arcPolynomial t =
      (2:ℂ) • P.generator t := by
  have hn : P.even = (shiftRatio s h:ℂ) • 1 - (1/2:ℂ) •
      (P.scaled false * P.scaled false) := by
    rw [P.even_eq,smul_smul,shiftRatio,Complex.ofReal_div,Complex.ofReal_pow,
      Complex.ofReal_natCast,div_eq_inv_mul (c s h:ℂ)]
  have he : P.evenᴴ = P.even := by simp [even,P.hermC]
  have hl (j : Bool) : (P.scaled j)ᴴ = P.scaled j := by
    cases j <;> simp [scaled,P.hermY,P.hermW]
  simp only [arcPolynomial,arcTangent,arcQuadratic,arcLinear,conjTranspose_add,
    conjTranspose_one,conjTranspose_sub,conjTranspose_smul,star_pow,star_mul',
    star_ofNat,Complex.star_def,Complex.conj_ofReal,Complex.conj_I,he,hl]
  simp only [hn,generator,ad_apply,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,
    Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc,mul_one,one_mul]
  linear_combination (norm := module)
    ((t:ℂ)^2 * Complex.I_sq) • (P.scaled false * P.scaled true) -
    ((t:ℂ)^2 * Complex.I_sq) • (P.scaled true * P.scaled false)

lemma arc_deriv_aux (t : ℝ) :
    ∃ z : ℝ, HasDerivAt P.arc
      ((z:ℂ) • P.arcPolynomial t + (arcScale s h t:ℂ) • P.arcTangent t) t := by
  have ht : ∀ x, 0 < arcSquare s h x := fun x => zero_lt_one.trans_le (arcSquare_one ..)
  have hd : Differentiable ℝ (arcScale s h) :=
    ((show Differentiable ℝ (arcSquare s h) by unfold arcSquare; fun_prop).sqrt
      (fun x => (ht x).ne')).inv (fun x => (Real.sqrt_pos.mpr (ht x)).ne')
  have he : HasDerivAt (fun u => (arcScale s h u:ℂ)) ((deriv (arcScale s h) t:ℝ):ℂ) t :=
    (hd t).hasDerivAt.ofReal_comp
  refine ⟨deriv (arcScale s h) t,?_⟩
  rw [add_comm]
  exact he.smul (P.arcPolynomial_deriv t)

lemma arc_logarithm (hs : 1 ≤ s) (t : ℝ) :
    ∃ Z : PairM α (Fin d), HasDerivAt P.arc Z t ∧ (P.arc t)ᴴ * Z = P.velocity t ∧
      Zᴴ * P.arc t = -P.velocity t := by
  obtain ⟨z,hz⟩ := P.arc_deriv_aux t
  refine ⟨_,hz,?_⟩
  have hc := (hz.star.mul hz).congr_of_eventuallyEq
    (show (fun u => (1 : PairM α (Fin d))) =ᶠ[nhds t] (fun u => (P.arc u)ᴴ * P.arc u)
      from Filter.Eventually.of_forall (fun u => (P.arc_unit hs u).symm))
  have he := hc.unique (hasDerivAt_const t (1 : PairM α (Fin d)))
  have ha (Z : PairM α (Fin d)) (h₁ : Zᴴ * P.arc t + (P.arc t)ᴴ * Z = 0)
      (h₂ : (P.arc t)ᴴ * Z - Zᴴ * P.arc t = (2:ℂ) • P.velocity t) :
      (P.arc t)ᴴ * Z = P.velocity t ∧ Zᴴ * P.arc t = -P.velocity t := by
    constructor
    · linear_combination (norm := module) (1/2:ℂ) • h₁ + (1/2:ℂ) • h₂
    linear_combination (norm := module) (1/2:ℂ) • h₁ - (1/2:ℂ) • h₂
  refine ha _ he ?_
  have h₀ := P.arc_skew t
  simp only [arc,conjTranspose_add,conjTranspose_smul,Complex.star_def,
    Complex.conj_ofReal,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,velocity]
  linear_combination (norm := module) (arcScale s h t:ℂ)^2 • h₀

lemma arc_deriv (hs : 1 ≤ s) (t : ℝ) :
    HasDerivAt P.arc (P.arc t * P.velocity t) t := by
  obtain ⟨Z,hz,he,_⟩ := P.arc_logarithm hs t
  rwa [← he,← mul_assoc,P.arc_unit' hs,one_mul]

lemma arc_deriv_star (hs : 1 ≤ s) (t : ℝ) :
    HasDerivAt (fun t => (P.arc t)ᴴ) (-(P.velocity t * (P.arc t)ᴴ)) t := by
  obtain ⟨Z,hz,_,he⟩ := P.arc_logarithm hs t
  rw [← neg_mul,← he,mul_assoc,P.arc_unit' hs,mul_one]
  exact hz.star

end Kpz.ThermalCurrent.Quadratic

