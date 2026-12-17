import Kpz.ThermalFlow.Stationary
import Kpz.ThermalCurrent.GatePackets
import Kpz.ThermalRegister.CurrentIncoming

/-!
# Spin propagation for a physical cell

When the spin representation occurs with multiplicity one on the
register, a rotation invariant state on an interval transmits just
a scalar multiple of the spin. The physical representation itself
can be reducible. Thus an entire cell of an arbitrary finite length
can be treated as a single site of the renewal process.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalCurrent Kpz.ThermalRegister
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker InnerProductSpace

namespace Kpz.ThermalFlow

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {d N n : ℕ} [NeZero d] {G : LieAlg N} {A : Rep G α}
    {η : Bond d} {β : ℝ} {R : Gate α d} {v : Fin N → ℝ} {q : One d}
    {U : Fin N → One d}

/-- Multiplicity one is only needed on the auxiliary register. -/
structure ScalarRegister (η : Bond d) (U : Fin N → One d) (v : Fin N → ℝ)
    (A : Rep G α) (R : Gate α d) where
  symmetry : ConservedRotations η R U A.T
  sectors : LaxData.Sectors A.T
  positive : 0 < A.cT
  dir : v ≠ 0

namespace ScalarRegister

open SpinInput
variable (h : ScalarRegister η U v A R) {P : Obs d n}

include h

omit [Nonempty α] in
theorem variance_pos : 0 < variance A v := by
  obtain ⟨b,hb⟩ := Function.ne_iff.mp h.dir
  exact mul_pos h.positive (Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨b,Finset.mem_univ b,sq_pos_of_ne_zero hb⟩)

omit [Nonempty α] in
theorem nonzero : ntr (A.act v * A.act v) ≠ 0 := by
  rw [LaxChain.ntr_act_mul_act]
  exact Complex.ofReal_ne_zero.mpr h.variance_pos.ne'

omit [Nonempty α] in
theorem spin_ne : A.act v ≠ 0 := fun hz => h.nonzero (by rw [hz,zero_mul,ntr_zero])

omit [Nonempty α] in
lemma covariant (hi : RotationInvariant η R P) : Covariant A (channel R.Ug P) :=
  channel_covariant P R.Ug_unitary.1 (D := fun b => sumSpin (U b) n)
    (fun b => sweep_commutes (h.symmetry.rotates b) n)
    (fun b => hi _ _ (h.symmetry.conserved b) (h.symmetry.rotates b))

omit [Nonempty α] in
theorem trace (hi : RotationInvariant η R P) (hn : ntr P = 1) (X : Mat α) :
    ntr (contract P (registerSweep R X n)) = ntr X :=
  (h.covariant hi).trace h.sectors (channel_one P R.Ug_unitary.1 hn) X

theorem stationary (hf : Fresh η β R) : Quadratic.Endpoint.Forgets η β R 1 :=
  forgets hf (fun _ => h.trace (RotationInvariant.free _ _ _ _) (freeState_normalized ..))

omit [Nonempty α] in
theorem transmit (hi : RotationInvariant η R P) :
    contract P (registerSweep R (A.act v) n) =
      transmission R (A.act v) n P • A.act v := by
  obtain ⟨z,hz⟩ := (h.covariant hi).act h.sectors h.positive.ne'
  have he : contract P (registerSweep R (A.act v) n) = z • A.act v := hz v
  rw [transmission_eq h.nonzero he,he]

theorem bound (hi : RotationInvariant η R P) (hp : 0 ≤ P) (hn : ntr P = 1) :
    ‖transmission R (A.act v) n P‖ ≤ 1 := by
  have hb := (contract_norm hp hn _).trans (norm_spin R (A.act v) n)
  rw [h.transmit hi,norm_smul] at hb
  exact le_of_mul_le_mul_right (hb.trans_eq (one_mul _).symm) (norm_pos_iff.mpr h.spin_ne)

theorem loss (hi : RotationInvariant η R P) (hp : 0 ≤ P) (hn : ntr P = 1) :
    2 * variance A v * ‖1 - transmission R (A.act v) n P‖ ≤
      (n * vertexCost R (A.act v)) ^ 2 := by
  let z := (transmission R (A.act v) n P).re
  have hz : (z:ℂ) = transmission R (A.act v) n P :=
    transmission_real (A.act_herm _) (IsSelfAdjoint.of_nonneg hp)
  have h₁ : z ≤ 1 := (Complex.re_le_norm _).trans (h.bound hi hp hn)
  have ht := h.transmit hi
  rw [← hz] at ht
  have hs := transmission_square (A.act_herm v) hn
    (LaxChain.ntr_act_mul_act A v) (h.trace hi hn _) ht 1
  rw [Complex.ofReal_one,one_smul] at hs
  refine le_trans ?_ ((square_le _ P hp hn).trans
    (pow_le_pow_left₀ (norm_nonneg _) (sweep_cost R (A.act v) n) 2))
  rw [hs,← hz,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h₁),variance]
  exact le_of_eq (by ring)

omit [Nonempty α] h in
theorem interval (η : Bond d) (R : Gate α d) (β : ℝ) (j : ℕ) : RotationInvariant η R (state η β j) :=
  fun _ _ hc _ => state_invariant η β hc j

theorem through_bound (β : ℝ) (j : ℕ) : ‖through η β R (A.act v) j‖ ≤ 1 :=
  h.bound (interval η R β j) (state_positive η β _) (state_normalized ..)

theorem piece_bound (β : ℝ) (j k : ℕ) (hk : k ≤ j) :
    ‖piece η β R (A.act v) j k‖ ≤ 1 :=
  h.bound ((interval η R β j).marginal (by omega : 0+k ≤ j+1))
    (marginal_nonnegative (state_positive η β j) (by omega))
    (marginal_normalized (state_normalized η β j) (by omega))

theorem through_loss (β : ℝ) (j : ℕ) :
    2 * variance A v * ‖1 - through η β R (A.act v) j‖ ≤
      ((j+1:ℝ) * vertexCost R (A.act v))^2 := by
  simpa only [through,Nat.cast_add,Nat.cast_one] using
    h.loss (interval η R β j) (state_positive η β _) (state_normalized ..)

theorem piece_loss (β : ℝ) (j k : ℕ) (hk : k ≤ j) :
    2 * variance A v * ‖1 - piece η β R (A.act v) j k‖ ≤ (k * vertexCost R (A.act v))^2 :=
  h.loss ((interval η R β j).marginal (by omega : 0+k ≤ j+1))
    (marginal_nonnegative (state_positive η β j) (by omega))
    (marginal_normalized (state_normalized η β j) (by omega))

end ScalarRegister
end Kpz.ThermalFlow
