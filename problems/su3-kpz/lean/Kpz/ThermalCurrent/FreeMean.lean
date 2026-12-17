import Kpz.ThermalCurrent.FreeApprox
import Kpz.ThermalCurrent.Compose

/-!
# No spin mean in the tracial register

Rotation invariance of the physical state passes to its prefix of
any length. Even when the cut lies strictly inside a finite interval,
the reduced channel therefore preserves normalized register trace.
-/

noncomputable section

open Matrix Filter Topology Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.LaxFamily Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.Yangian
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]
    {d : ℕ} [NeZero d] {η : Bond d} {β : ℝ} {G : GibbsLimit η β} {R : Gate α d}

variable {N : ℕ} {D : LieAlg N} {A : Rep D α} {V : Rep D (Fin d)}
    {Q : Matrix α α ℂ} {h : Two d} {r k : ℕ}

theorem prefixRegister_eq_pad (R : Gate α d) (Q : Matrix α α ℂ) (hk : k ≤ r) :
    prefixRegister R Q r k = pad r 0 (registerSweep R Q k) := by
  have h : 0+k ≤ r := by omega
  rw [registerSweep, pad_mul _ _ h, pad_mul _ _ h, pad_star, pad_aux, pad_prefix R hk]
  rfl

theorem Rotates.prefix_trace (hr : Rotates R A V) (S : LaxData.Sectors A.T)
    {P : Obs d r} (hp : Block.SpinInvariant V P) (hn : ntr P = 1)
    (Q : Matrix α α ℂ) (hk : k ≤ r) :
    ntr (P * ptrA (prefixRegister R Q r k)) = ntr Q := by
  have h : 0+k ≤ r := by omega
  rw [prefixRegister_eq_pad R Q hk, ← contract_ntr, contract_marginal]
  exact hr.trace S (hp.marginal h) (Block.marginal_normalized hn h) Q

theorem Rotates.box_trace (hr : Rotates R A V) (S : LaxData.Sectors A.T)
    (he : η.h = toCfg h) (hi : Invariant V h) (β : ℝ) (Q : Matrix α α ℂ) (a : ℤ) :
    ∀ᶠ t in atTop, gibbs (free η α (edges t)) β (boxRegister R Q a t) = ntr Q := by
  filter_upwards [eventually_ge_atTop a.natAbs] with t ht
  rw [free,gibbs_joint,← Block.freeState_eval]
  exact hr.prefix_trace S (Block.free_invariant he hi β _) (Block.freeState_normalized _ _ _) Q
    (by unfold edges; omega)

theorem Rotates.free_pairing (hr : Rotates R A V) (S : LaxData.Sectors A.T)
    (he : η.h = toCfg h) (hi : Invariant V h) (β : ℝ) (hQ : ntr Q = 0) (a : ℤ)
    (X : ∀ t : ℕ, Joint α d (edges t+1)) :
    ∀ᶠ t in atTop, covariance (free η α (edges t)) (X t) (boxRegister R Q a t) β =
      ntr (Block.freeState η β (edges t+1) * ptrA ((X t)ᴴ * boxRegister R Q a t)) := by
  filter_upwards [hr.box_trace S he hi β Q a] with t ht
  rw [covariance,connected,ht,hQ,mul_zero,sub_zero,free,gibbs_joint,Block.freeState_eval]

end Kpz.ThermalCurrent
