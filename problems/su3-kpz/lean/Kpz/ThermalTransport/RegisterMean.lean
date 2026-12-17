import Kpz.ThermalTransport.Rotations
import Kpz.ThermalCurrent.FreeMean

/-!
# Vanishing register mean for reducible spins

The block channel transports commutators to commutators. Its normalized
trace on a spin direction therefore vanishes without any assumption on
the multiplicity of the spin or on stationarity of the trace.
-/

noncomputable section
open Matrix Finset Filter Kpz.Setting Kpz.Rows Kpz.Rows.Finite Kpz.Lax Kpz.CurrentBound Kpz.LaxFamily
open Kpz.ThermalState Kpz.ThermalState.Block Kpz.ThermalCurrent Kpz.Yangian
open scoped Kronecker Matrix.Norms.L2Operator

namespace Kpz.ThermalTransport
open Auxiliary

variable {d n m N : ℕ} [NeZero d] {η : Bond d} {β : ℝ}
    {α : Type} [Fintype α] [DecidableEq α] {R : Gate α d}
    {P : Obs d n} {Q : Matrix α α ℂ} {T : Fin N → One d} {B : Fin N → Matrix α α ℂ}

namespace ConservedRotations

theorem channel_ad (h : ConservedRotations η R T B) (hp : RotationInvariant η R P)
    (i : Fin N) (X : Matrix α α ℂ) :
    channel R.Ug P (adM (B i) X) = adM (B i) (channel R.Ug P X) := by
  change contract P (vcj R.Ug (adM (B i) X)) = adM (B i) (contract P (vcj R.Ug X))
  rw [vcj_adM (T := B) (D := fun j => sumSpin (T j) n)
    R.Ug_unitary.1 R.Ug_unitary.2 (fun j => (sweep_commutes (h.rotates j) n).eq)]
  exact contract_ad P _ _ (hp _ _ (h.conserved i) (h.rotates i))

theorem channel_zero (h : ConservedRotations η R T B) (hQ : CommutatorDirection B Q)
    (hp : RotationInvariant η R P) : ntr (channel R.Ug P Q) = 0 := by
  obtain ⟨a,ha,Z,hZ⟩ := hQ
  have hz : ntr (channel R.Ug P (∑ i, adM (B i) (Z i))) = 0 := by
    rw [map_sum,ntr_sum]
    apply sum_eq_zero
    intro i _
    rw [h.channel_ad hp,ad_apply,ntr_sub,ntr_mul_comm,sub_self]
  rw [hZ,map_smul,ntr_smul] at hz
  exact (mul_eq_zero.mp hz).resolve_left ha

variable [Nonempty α]

lemma prefix_zero (h : ConservedRotations η R T B) (hQ : CommutatorDirection B Q)
    (hp : RotationInvariant η R P) (hm : m ≤ n) :
    ntr (P * ptrA (prefixRegister R Q n m)) = 0 := by
  rw [prefixRegister_eq_pad R Q hm, ← contract_ntr, contract_marginal]
  exact h.channel_zero hQ (hp.marginal (by omega : 0+m ≤ n))

theorem box_zero (h : ConservedRotations η R T B) (hQ : CommutatorDirection B Q)
    (β : ℝ) (a : ℤ) :
    ∀ᶠ t : ℕ in atTop, gibbs (free η α (edges t)) β (boxRegister R Q a t) = 0 := by
  filter_upwards [eventually_ge_atTop a.natAbs] with t ht
  rw [free,gibbs_joint,← Block.freeState_eval]
  exact h.prefix_zero hQ (RotationInvariant.free _ _ _ _) (by unfold edges; omega)

end ConservedRotations

end Kpz.ThermalTransport
