import Kpz.YangianEnergy.WardAxis

/-!
# The bulk Ward identity for the rational hierarchy

The finite-ring estimate applies to every observable in the central
cells, including a partial energy times a partial spin. Only its norm
and the distance to the two ends enter the bound.
-/

noncomputable section

open Matrix Finset Filter Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.Setting Kpz.ThermalHierarchy
open scoped Topology Matrix.Norms.L2Operator

namespace Kpz.Yangian

open Periodic Cells Kpz.ThermalState Kpz.ThermalState.Block

variable {N d m n L : ℕ} [NeZero d] [NeZero L] {G : LieAlg N} {V : Rep G (Fin d)}
    {h : Two d} {q : One d} {σ : ℝ} {v : Fin N → ℝ}

variable [NeZero m] {x : Flows} {s r : ℕ}

namespace Periodic

omit [NeZero d] [NeZero L] in
lemma canonical_ordered (H A Y : ChainOp d L) :
    ‖gibbs H 1 (spinDeriv A Y)‖ = ‖canonical H A (adM Y H)‖ := by
  have he : canonical H A (spinDeriv H Y) = -gibbs H 1 (spinDeriv Y A) := by
    change kubo H 1 (spinDeriv H Y) A - _ = _
    rw [gibbs_spinDeriv H H Y 1 (Commute.refl _), zero_mul, sub_zero]
    simpa using kubo_commutator H Y A 1
  have ha : spinDeriv A Y = -spinDeriv Y A := by rw [spinDeriv,spinDeriv,← smul_neg,neg_sub]
  have hb : spinDeriv H Y = -Complex.I • adM Y H := by
    rw [spinDeriv,← ad_apply,ad_skew,neg_smul,smul_neg]
  rw [ha,gibbs_neg,← he,hb,map_smul,norm_smul,norm_neg,Complex.norm_I,one_mul]

end Periodic

namespace RationalSquare

theorem bulk_ward (Q : RationalSquare V) (v : Fin N → ℝ) (hx : 2 * width x < m) :
    ∃ D : BufferRate, ∀ {L s : ℕ} [NeZero L] {A : Obs d (m*L)},
      Middle m L s A →
      ‖gibbs (Q.flow (m*L) x) 1 (spinDeriv A (ordered V (V.act v) (m*L)))‖ ≤
        D.bound s (m*L) * ‖A‖ := by
  have hw : width x ≤ m := by omega
  have hj (j : x.support) : 2*j.val+2 < m := by
    have := width_le.mp le_rfl j.val j.property
    omega
  choose D hd using fun j : x.support => Q.axis_ward v hw (hj j)
  let B := fun j : x.support => (D j).times ‖x j‖ 0
  refine ⟨BufferRate.family x.support.attach B,?_⟩
  intro L s inst A ha
  rw [canonical_ordered]
  let H := Q.flow (m*L) x
  let T := (canonical H A).comp (adM (ordered V (V.act v) (m*L)))
  change ‖T (Q.flow (m*L) x)‖ ≤ _
  rw [Q.flow_sum,← sum_attach x.support, map_sum]
  have ht (j : x.support) : ‖T (x j • Q.chargeAt (m*L) j.val)‖ ≤
      (B j).bound s (m*L) * ‖A‖ := by
    unfold B
    rw [← Complex.coe_smul, map_smul, norm_smul, Complex.norm_real,
      BufferRate.times_eq _ (norm_nonneg _),pow_zero,mul_one]
    exact (mul_le_mul_of_nonneg_left (hd j ha) (norm_nonneg _)).trans_eq (by ring)
  refine (norm_sum_le_of_le _ fun j _ => ht j).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (BufferRate.family_le _ _ _) (norm_nonneg _)

end RationalSquare
end Kpz.Yangian
