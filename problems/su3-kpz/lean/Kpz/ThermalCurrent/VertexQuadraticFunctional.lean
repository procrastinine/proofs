import Kpz.ThermalCurrent.VertexQuadraticProducts
import Kpz.ThermalCurrent.VertexQuadraticScalar

/-!
# Subtracting the stationary expectation

For a faithful density fixed by the ordinary block law, stationarity
extends by complex linearity to the full register algebra. The part
with zero expectation is controlled by the tracial quotient norm.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s p : ℕ} {G : LieAlg N} {V : Rep G (Fin p)} {h : ℝ}

namespace Quadratic

variable (P : Quadratic V α s h)


open Kpz.ThermalRegister Kpz.ThermalRegister.Casimir

variable {M : Fin N → Mat α}

open Kpz.Lax Kpz.Setting Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalTransport.Auxiliary
open scoped MatrixOrder ComplexOrder InnerProductSpace

variable {ρ X Y : Mat α}

variable [NeZero d] {η : Bond d} {β u : ℝ}

open Kpz.Profile.Scatter.Gap Kpz.ThermalState.Block.Segment
open Filter Topology
namespace Mixing

variable [Nonempty α] {n m : ℕ} {R : Gate α d} {j : ℕ} {θ : ℝ}

def expectation (ρ : Mat α) : Mat α →ₗ[ℂ] ℂ where
  toFun X := ntr (ρ*X)
  map_add' _ _ := by rw [Matrix.mul_add,ntr_add]
  map_smul' _ _ := by rw [Matrix.mul_smul,ntr_smul]; rfl

omit [Nonempty α] in
lemma expectation_apply (ρ X : Mat α) : expectation ρ X = ntr (ρ*X) := rfl

omit [Nonempty α] in
lemma expectation_one (hn : ntr ρ = 1) : expectation ρ 1 = 1 := by
  rw [expectation_apply,mul_one,hn]

def remainder (ρ : Mat α) : Module.End ℂ (Mat α) :=
  LinearMap.id - (expectation ρ).smulRight 1

omit [Nonempty α] in
lemma remainder_apply (ρ X : Mat α) : remainder ρ X = X - expectation ρ X • 1 := rfl

omit [Nonempty α] in
lemma remainder_one (hn : ntr ρ = 1) : remainder ρ 1 = 0 := by
  rw [remainder_apply,expectation_one hn,one_smul,sub_self]

omit [Nonempty α] in
lemma expectation_remainder (hn : ntr ρ = 1) (X : Mat α) :
    expectation ρ (remainder ρ X) = 0 := by
  rw [remainder_apply,map_sub,map_smul,smul_eq_mul,expectation_one hn,mul_one,sub_self]

lemma expectation_bound (hf : Faithful ρ) (X : Mat α) : ‖expectation ρ X‖ ≤ 2*‖X‖ :=
  (Endpoint.trace_bound _).trans ((norm_mul_le ..).trans
    (mul_le_mul_of_nonneg_right (norm_of_upper hf.nonnegative (by norm_num) hf.upper) (norm_nonneg _)))

lemma remainder_bound (hf : Faithful ρ) (hn : ntr ρ = 1) (X : Mat α) :
    ‖remainder ρ X‖ ≤ 3 * ‖remove X‖ := by
  have hm : remainder ρ X = remainder ρ (remove X) := by
    rw [remove_apply,map_sub,map_smul,remainder_one hn,smul_zero,sub_zero]
  rw [hm,remainder_apply]
  refine (norm_sub_le ..).trans ?_
  rw [norm_smul,norm_one,mul_one]
  linarith [expectation_bound hf (remove X)]

variable {P} {W : P.Register d u} {L : Law} (H : W.Equilibrium η β L ρ)
include H

omit [Nonempty α] in
private lemma real_average (X : Mat α) :
    HasSum (fun i => L.w i * (expectation ρ (W.blockMap η β i X)).re) (expectation ρ X).re := by
  have he (Y : Mat α) :
      (expectation ρ Y).re = (Fintype.card α:ℝ)⁻¹ * mean ρ Y := by
    rw [expectation_apply,ntr,← Complex.ofReal_natCast,← Complex.ofReal_inv,
      Complex.re_ofReal_mul,mean]
  have ht : HasSum (fun j => L.w j * mean ρ (W.blockMap η β j X)) (mean ρ X) := by
    apply (hasSum_nat_add_iff (f:=fun j => L.physicalWeight j *
      mean ρ (W.blockMap η β (j-1) X)) (g:=mean ρ X) 1).mpr
    simpa only [sum_range_one,Law.physicalWeight,zero_mul,add_zero] using H.average X
  simp_rw [he,mul_left_comm (L.w _) (Fintype.card α:ℝ)⁻¹]
  exact ht.mul_left _

omit [Nonempty α] in
lemma complex_average (X : Mat α) :
    HasSum (fun i => (L.w i:ℂ) * expectation ρ (W.blockMap η β i X))
      (expectation ρ X) := by
  rw [Complex.hasSum_iff]
  constructor
  · simp only [Complex.re_ofReal_mul]
    exact real_average H X
  · have ht := real_average H ((-Complex.I) • X)
    simpa [map_smul,Complex.mul_re,Complex.mul_im] using ht

omit [Nonempty α] in
lemma zero_average (hn : ntr ρ = 1) (X : Mat α) :
    HasSum (fun i => (L.w i:ℂ) *
      expectation ρ (W.blockMap η β i (remainder ρ X))) 0 := by
  simpa only [expectation_remainder hn] using complex_average H (remainder ρ X)

end Mixing
end Quadratic
end Kpz.ThermalCurrent
