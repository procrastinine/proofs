import Kpz.Profile.WaveExchangeEvaluate
import Kpz.Profile.ScatterWardEqual
import Kpz.Profile.ScatterPartialCharge

/-!
# Trace of the highest weight compression
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Filter Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open scoped Matrix.Norms.L2Operator Topology Kronecker ComplexConjugate

namespace Kpz.Profile.Scatter

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {d a s t : ℕ}


open Kpz.Rows Kpz.Rows.Gate Braid

lemma topColumn_projection (v : ι → ℂ) :
    topColumn κ v * (topColumn κ v)ᴴ = auxHom ι κ (vecMulVec v (star v)) := by
  ext ⟨i,r⟩ ⟨j,s⟩
  simp only [Matrix.mul_apply,conjTranspose_apply,topColumn,of_apply,auxHom_apply,
    kronecker_apply, Matrix.one_apply, vecMulVec_apply,Pi.star_apply,ite_mul,
    zero_mul, sum_ite_eq, mem_univ,ite_true]
  by_cases h : r = s
  · simp [h]
  simp [h,Ne.symm h]

/-- Dimension of the rectangular module with height `a` and width `s`. -/
def rectangleCard (ha : a ≤ d) (s : ℕ) : ℕ := Fintype.card (RectangleBasis ha s)

lemma rectangleCard_pos (ha : a ≤ d) (s : ℕ) : 0 < rectangleCard ha s := Fintype.card_pos

namespace RectangleModule

variable [NeZero d] (U : RectangleModule ι d a t) (R : RectangleModule κ d a s)

include R in
lemma equal_card_le (S : RectangleModule ι d a s) : Fintype.card κ ≤ Fintype.card ι := by
  obtain ⟨V,hV,_⟩ := R.equal_isometry S
  have h := (rank_mul_le_right Vᴴ V).trans (rank_le_card_height V)
  rwa [hV,rank_one] at h

include R in
lemma card_eq (ha : a ≤ d) : Fintype.card κ = rectangleCard ha s :=
  le_antisymm (R.equal_card_le (exteriorRectangle ha s)) ((exteriorRectangle ha s).equal_card_le R)

lemma InvariantPair.trace {U : RectangleModule ι d a t} {R : RectangleModule κ d a s}
    {M : Matrix (ι × κ) (ι × κ) ℂ} (h : U.InvariantPair R M) :
    tauA (U.compressTop M) = tauA M := by
  obtain ⟨c,hc⟩ := U.commutant (ptrS M) fun i j => partial_commute (auxHom ι κ)
    (fun A => tau_aux_partial A M) (h i j) (fun _ => (aux_site_comm _ _).symm)
  have ht := trace_partial M
  rw [hc,tauA_smul,tauA_one,mul_one] at ht
  have he := tau_aux_partial (vecMulVec U.ξ (star U.ξ)) M
  rw [hc,ht,Matrix.mul_smul,Matrix.mul_one,tauA_smul,← topColumn_projection] at he
  conv_lhs at he => rhs; rw [tauA,trace_vecMulVec,dotProduct_comm,U.unit]
  rw [mul_one] at he
  rw [compressTop,tauA,trace_mul_comm,← Matrix.mul_assoc]
  conv_rhs at he => rw [tauA,Fintype.card_prod,Nat.cast_mul,mul_inv]
  apply mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero (α := ι))) :
    (Fintype.card ι:ℂ)⁻¹ ≠ 0)
  linear_combination -he

lemma trace_projection (ha : a ≤ d) :
    tauA (U.compressTop (U.joined R).topProjector) =
      (rectangleCard ha (t+s):ℂ) / ((rectangleCard ha t:ℂ) * rectangleCard ha s) := by
  rw [(U.joined_invariant R).trace,tauA,Primitive.topProjector_trace,Fintype.card_prod,
    Nat.cast_mul,(U.joined R).compress.card_eq ha,U.card_eq ha,R.card_eq ha,div_eq_inv_mul]

end RectangleModule


end Kpz.Profile.Scatter
