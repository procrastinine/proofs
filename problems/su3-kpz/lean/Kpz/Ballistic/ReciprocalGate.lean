import Kpz.Ballistic.LadderGate

/-!
# The quadratic gate in reciprocal coordinates

Multiplying the numerator and denominator by the square of the
reciprocal parameter gives a smooth extension at zero. Its derivative
reads off the split Casimir plus a scalar.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

open Kpz.Yangian Kpz.ThermalDefect Kpz.ThermalCurrent.Quadratic

namespace LadderGate
variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {N d s : ℕ}
    [NeZero d] {𝔤 : LieAlg N} {V : Rep 𝔤 (Fin d)}
    {h σ : ℝ} {k : Two d} {η : Bond d} {y : Fin N → ℝ}
    (P : Quadratic V α s h)

def square (s : ℕ) (h t : ℝ) := 1 + 2*c s h*t^2 + ((width s h)^2-(h/6)^2)^2/16*t^4

lemma square_zero : square s h 0 = 1 := by simp [square]

lemma square_first : HasDerivAt (square s h) 0 0 := by
  have hd := hasDerivAt_id' (0:ℝ)
  have h₁ := ((hd.pow 2).const_mul (2*c s h)).const_add 1
  have h₂ := (hd.pow 4).const_mul (((width s h)^2-(h/6)^2)^2/16)
  simpa using! h₁.add h₂

def numerator (t : ℝ) : Term α d :=
  1 + (t:ℂ) • Complex.I • P.W + (t:ℂ)^2 • P.L 0

def reciprocal (t : ℝ) : Term α d :=
  ((Real.sqrt (square s h t):ℂ)⁻¹) • numerator P t

omit [NeZero d] [Nonempty α] in
lemma base : reciprocal P 0 = 1 := by simp [reciprocal,numerator,square_zero]

omit [NeZero d] [Nonempty α] in
lemma first : HasDerivAt (reciprocal P) (Complex.I • P.W) 0 := by
  have h₀ : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
  have hn : HasDerivAt (numerator P) (Complex.I • P.W) 0 := by
    simpa using! ((h₀.smul_const (Complex.I • P.W)).const_add 1).add
      ((h₀.pow 2).smul_const (P.L 0))
  have he := (square_first (s:=s) (h:=h)).sqrt (by simp [square_zero])
  have hd := he.ofReal_comp.fun_inv (by simp [square_zero])
  simpa only [square_zero,Real.sqrt_one,Complex.ofReal_one,inv_one,one_smul,zero_div,
    Complex.ofReal_zero,neg_zero,zero_smul,add_zero] using! hd.smul hn

omit [NeZero d] [Nonempty α] in
lemma smooth_at_zero : ContDiffAt ℝ 2 (reciprocal P) 0 := by
  have hsq : ContDiffAt ℝ 2 (square s h) 0 := by unfold square; fun_prop
  have hrt := hsq.sqrt (by simp [square_zero])
  have hc : ContDiff ℝ 2 (fun x : ℝ => (x:ℂ)) := Complex.ofRealCLM.contDiff
  have hn : ContDiffAt ℝ 2 (numerator P) 0 := by unfold numerator; fun_prop
  exact ((hc.contDiffAt.comp 0 hrt).inv (by simp [square_zero])).smul hn

omit [NeZero d] [Nonempty α] in
lemma at_inv (t : ℝ) (ht : t ≠ 0) : reciprocal P t = (P.gate t⁻¹).R := by
  have hr : Real.sqrt (square s h t) = t^2 * r s h t⁻¹ := by
    have hp := r_pos s P.pos t⁻¹
    have he : square s h t = (t^2 * r s h t⁻¹)^2 := by
      rw [mul_pow,r_sq,square]
      field_simp
    rw [he,Real.sqrt_sq (by positivity)]
  have hv : (t:ℂ) ≠ 0 := by exact_mod_cast ht
  have hl : numerator P t = (t:ℂ)^2 • P.L t⁻¹ := by
    simp only [numerator,L,Complex.ofReal_zero,Complex.ofReal_inv,smul_add,smul_sub,
      smul_smul,mul_add,← mul_pow,mul_inv_cancel₀ hv,one_pow,
      show (t:ℂ)^2 * (Complex.I * (t:ℂ)⁻¹) = t * Complex.I by field_simp]
    module
  rw [reciprocal,hr,hl,Complex.ofReal_mul,Complex.ofReal_pow,mul_inv,smul_smul,
    mul_right_comm,inv_mul_cancel₀ (pow_ne_zero _ hv),one_mul]
  rfl

end LadderGate

end Kpz.Ballistic
