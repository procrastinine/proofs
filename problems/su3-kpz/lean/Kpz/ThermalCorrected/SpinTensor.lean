import Kpz.ThermalCorrected.SpinInvariant
import Kpz.LaxFamily.PermAux
import Kpz.ThermalCurrent.Contraction

/-!
# Two tensor traces of spin commutators

The normalized trace over the register and the invariant physical
state leave opposite factors open. Each trace converts a commutator
of pure tensors into a scalar second moment times a commutator.
-/

noncomputable section
namespace Kpz.ThermalTransport.FiniteRow.SpinMoment

open Kpz.Yangian.Corrected Complex Matrix Kpz.LaxFamily Kpz.ThermalCurrent
open scoped Kronecker
attribute [local instance 100] LieRing.ofAssociativeRing

variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
variable {T : Cartesian (Matrix α α ℂ)} {Q Z : Cartesian (Matrix ι ι ℂ)}
variable {P : Matrix ι ι ℂ}

def spinBond (T : Cartesian (Matrix α α ℂ)) (Q : Cartesian (Matrix ι ι ℂ)) :=
  ∑ a, T a ⊗ₖ Q a

def state (P : Matrix ι ι ℂ) : Matrix ι ι ℂ →ₗ[ℂ] ℂ :=
  (ntrL ι).comp (LinearMap.mul ℂ _ P)

lemma state_apply (P X : Matrix ι ι ℂ) : state P X = ntr (P*X) := rfl

lemma state_invariant (h : Cartesian.Vector Q Q) (hp : ∀ i, Commute P (Q i)) :
    Invariant (state P) Q := by
  refine ⟨h,fun i y => ?_⟩
  rw [Ring.lie_def,map_sub,state_apply,state_apply,← Matrix.mul_assoc,
    (hp i).eq,Matrix.mul_assoc,ntr_mul_comm (Q i),Matrix.mul_assoc,sub_self]

lemma trace_invariant (h : Cartesian.Vector T T) : Invariant (ntrL α) T := by
  refine ⟨h,fun i y => ?_⟩
  rw [Ring.lie_def,map_sub,ntrL_apply,ntrL_apply,ntr_mul_comm,sub_self]

lemma contract_tensor (P : Matrix ι ι ℂ) (X : Matrix α α ℂ) (Y : Matrix ι ι ℂ) :
    contract P (X ⊗ₖ Y) = state P Y • X := by
  rw [contract_eq,Kpz.CurrentBound.siteHom_apply,← mul_kronecker_mul,Matrix.one_mul,trR_kron]
  rfl

lemma trace_bracket (X Y : Matrix α α ℂ) (U V : Matrix ι ι ℂ) :
    trL ⁅X ⊗ₖ U,Y ⊗ₖ V⁆ = ntrL α (X*Y) • ⁅U,V⁆ := by
  rw [Ring.lie_def,Ring.lie_def,trL_sub,← mul_kronecker_mul,← mul_kronecker_mul,
    trL_kron,trL_kron,ntr_mul_comm Y,ntrL_apply,smul_sub]

lemma contract_bracket (X Y : Matrix α α ℂ) {U : Matrix ι ι ℂ}
    (V : Matrix ι ι ℂ) (h : Static (state P) U) :
    contract P ⁅X ⊗ₖ U,Y ⊗ₖ V⁆ = state P (U*V) • ⁅X,Y⁆ := by
  rw [Ring.lie_def,Ring.lie_def,map_sub,← mul_kronecker_mul,← mul_kronecker_mul,
    contract_tensor,contract_tensor,← h.roll V,smul_sub]

end Kpz.ThermalTransport.FiniteRow.SpinMoment
