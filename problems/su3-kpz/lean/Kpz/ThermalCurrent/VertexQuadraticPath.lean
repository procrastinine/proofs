import Kpz.ThermalCurrent.VertexQuadraticParameters
import Kpz.ThermalRegister.CurrentQuadratic

/-!
# The exact scalar parametrization of a quadratic crossing

A single compact family of coefficients works for all widths and
rapidities. The two matrices in the nonconstant part are the same
ones as in the one-site current expansion.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped ContDiff Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

namespace Quadratic

variable (P : Quadratic V α s h)


open Kpz.ThermalRegister Kpz.ThermalRegister.Casimir

variable {M : Fin N → Mat α}

open Kpz.Lax Kpz.Setting Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary
open scoped MatrixOrder ComplexOrder InnerProductSpace

variable {ρ X Y : Mat α}

variable [NeZero d] {η : Bond d} {β u : ℝ}

open Kpz.ThermalRegister.Response Kpz.ThermalHierarchy
namespace Scaling

private lemma scalar_identity (h : ℝ) (p : Params) (t : ℝ) (ht : 0 < radical h p t) :
    p.2 * scalar h p t = (1-t)^2/root h p t - 1 := by
  have hp : 0 < root h p t := Real.sqrt_pos.2 ht
  have hx : 0 < root h p t + (1-t)^2 := by positivity
  have hr : (root h p t)^2 = radical h p t := Real.sq_sqrt ht.le
  unfold scalar
  field_simp
  unfold radical at hr
  linear_combination hr

private lemma rescaled (hs : 1 ≤ s) (hu : 0 < u) (z : ℝ) (hh : 0 < h) :
    coeff (scalar h) s u z = (u-z)^2 / r s h (u-z) - 1 ∧
    coeff (linear h) s u z = (u-z)*s / r s h (u-z) ∧
    coeff (constant h) s u z = (s:ℝ)^2 / r s h (u-z) := by
  have hr := r_pos s hh (u-z)
  have hu' := scalar_identity h (params s u) (u⁻¹*z) (positive hh hs hu _)
  rw [ratio hh hs hu] at hu'
  refine ⟨hu'.trans ?_,?_,?_⟩
  · field_simp
  · rw [coeff,linear,ratio hh hs hu]
    field_simp
  · rw [coeff,constant,ratio hh hs hu]
    change (s:ℝ)/u * (s/u / _) = _
    field_simp

omit [NeZero d] in
private lemma numerator (hs : 1 ≤ s) (z : ℝ) :
    P.L z = (z:ℂ)^2 • (1 : PairM α (Fin d)) +
      ((z:ℂ)*s) • leading P + (s:ℂ)^2 • Response.residual P := by
  have hs' : (s:ℂ) ≠ 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mp hs
  have hA : (s:ℂ) • leading P = Complex.I • P.W := by
    rw [leading,scaled,ite_eq_right (by decide),smul_comm,smul_smul (s:ℂ),mul_inv_cancel₀ hs',one_smul]
  have hB : (s:ℂ)^2 • Response.residual P = P.C - Complex.I • P.Y := by
    rw [Response.residual,even,scaled,ite_eq_left rfl,smul_sub,smul_smul,
      mul_inv_cancel₀ (pow_ne_zero _ hs'),one_smul,smul_comm,smul_smul ((s:ℂ)^2),
      mul_inv_cancel₀ (pow_ne_zero _ hs'),one_smul]
  rw [mul_smul,hA,hB,L,Quadratic.C]
  module

omit [NeZero d] in
theorem gate_coefficients (hs : 1 ≤ s) (hu : 0 < u) :
    (fun z => (P.gate (u-z)).R) = fun z =>
      1 + (coeff (scalar h) s u z • (1 : PairM α (Fin d)) +
        coeff (linear h) s u z • leading P +
        coeff (constant h) s u z • Response.residual P) := by
  funext z
  obtain ⟨ha,hb,hc⟩ := rescaled hs hu z P.pos
  rw [ha,hb,hc,← Complex.coe_smul,← Complex.coe_smul,← Complex.coe_smul]
  change (r s h (u-z):ℂ)⁻¹ • P.L (u-z) = _
  rw [numerator P hs]
  push_cast
  simp only [div_eq_mul_inv]
  module

end Scaling
end Quadratic
end Kpz.ThermalCurrent
