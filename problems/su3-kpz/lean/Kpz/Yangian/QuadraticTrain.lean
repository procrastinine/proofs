import Kpz.Yangian.AuxBraid
import Kpz.Yangian.RationalSquare
import Kpz.ThermalCurrent.VertexQuadraticExchange
import Kpz.ThermalCurrent.VertexTrain

/-!
# Physical Sutherland identity for a quadratic auxiliary gate

Differentiating the mixed braid at equal physical rapidities gives
the commutator with the physical Hamiltonian. The derivative of the
scalar normalization cancels between the two endpoint terms.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.Yangian
open scoped Matrix.Norms.Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent.Quadratic

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}
    (P : Quadratic V α s h)

def tangent (u : ℝ) : PairM α (Fin d) :=
  (2 * (u : ℂ)) • 1 + Complex.I • P.W

lemma hasDeriv_L (u : ℝ) : HasDerivAt P.L (P.tangent u) u := by
  have h0 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := Complex.ofRealCLM.hasDerivAt
  have h1 := (((h0.pow 2).add_const (c s h : ℂ)).smul_const
    (1 : PairM α (Fin d))).sub_const ((1/2:ℂ) • P.W^2)
  have h2 := ((h0.smul_const P.W).sub_const P.Y).const_smul Complex.I
  simpa only [L, tangent, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one, one_smul]
    using! h1.add h2

include P in
lemma differentiable_inv : Differentiable ℝ (fun u => (r s h u : ℂ)⁻¹) := by
  have hr : Differentiable ℝ (r s h) := by
    unfold r
    apply Differentiable.sqrt (by fun_prop)
    intro u
    rw [← r_sq]
    exact pow_ne_zero _ (r_pos s P.pos u).ne'
  exact (Complex.ofRealCLM.differentiable.comp hr).inv fun u => by
    change (r s h u : ℂ) ≠ 0
    exact_mod_cast (r_pos s P.pos u).ne'

lemma hasDeriv_gate (u : ℝ) :
    HasDerivAt (fun v => (P.gate v).R)
      ((r s h u : ℂ)⁻¹ • P.tangent u + deriv (fun t => (r s h t : ℂ)⁻¹) u • P.L u) u :=
  (P.differentiable_inv u).hasDerivAt.smul (P.hasDeriv_L u)

lemma continuous_gate : Continuous (fun v => (P.gate v).R) :=
  continuous_iff_continuousAt.mpr fun u => (P.hasDeriv_gate u).continuousAt

lemma ordered (u v : ℝ) :
    AuxiliarySpin.Exchange P.T P.J V u v (P.gate (u-v)).R :=
  ⟨P.rotate _, P.exchange _ _⟩

variable [Nonempty α] [NeZero d] (Q : RationalSquare V)

theorem braid (u v w : ℝ) :
    emb12 (P.gate (u-v)).R * emb13 (P.gate (u-w)).R * emb23 (Q.R (v-w)) =
    emb23 (Q.R (v-w)) * emb13 (P.gate (u-w)).R * emb12 (P.gate (u-v)).R :=
  AuxiliarySpin.yang_baxter P.connected P.continuous_gate P.continuous_gate
    Q.labels.continuous_op P.ordered P.ordered Q.labels.gate u v w

theorem sutherland (u : ℝ) :
    TraceTrain.Relation Q.h8 (P.gate u) (deriv (fun t => (P.gate t).R) u) := by
  apply differentiated_ybe (P.hasDeriv_gate u).differentiableAt.hasDerivAt Q.regular
    (TensorSquare.physical_deriv Q.labels Q.symmetric)
  intro e
  simpa only [sub_zero, sub_neg_eq_add, zero_add] using P.braid Q u 0 (-e)

/-- The scalar part of the derivative cancels in the difference. -/
theorem train_tangent (u : ℝ) :
    TraceTrain.Relation Q.h8 (P.gate u) ((r s h u : ℂ)⁻¹ • P.tangent u) := by
  have hp := differentiated_ybe (P.hasDeriv_gate u) Q.regular
    (TensorSquare.physical_deriv Q.labels Q.symmetric) (fun e => by
      simpa only [sub_zero, sub_neg_eq_add, zero_add] using P.braid Q u 0 (-e))
  rw [TraceTrain.Relation]
  refine hp.trans ?_
  simp only [gate, emb13_add, emb12_add, emb12_smul, emb13_smul, add_mul, mul_add,
    smul_mul_assoc, mul_smul_comm]
  module

variable {H : Two d} {σ : ℝ} {y : Fin N → ℝ}

include Q in
/-- For a general invariant bond satisfying the test, the tangent is
scaled by half the coefficient of its two-site spin difference. -/
theorem physical (hi : Invariant V H) (hy : y ≠ 0) (ht : Test V H σ (V.act y)) (u : ℝ) :
    TraceTrain.Relation H (P.gate u) (((σ/2:ℝ):ℂ) • (r s h u : ℂ)⁻¹ • P.tangent u) := by
  obtain ⟨z,hz⟩ := ((Q.test y).classify Q.invariant hy (by norm_num) hi hy).mp ht
  have he := P.train_tangent Q u
  rw [TraceTrain.Relation] at he
  rw [TraceTrain.Relation, hz]
  simp only [emb23_add, emb23_smul, emb23_one, ad_apply, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, mul_one, one_mul, emb13_smul, emb12_smul] at he ⊢
  linear_combination (norm := module) (((σ/2:ℝ):ℂ)) • he

end Kpz.ThermalCurrent.Quadratic

