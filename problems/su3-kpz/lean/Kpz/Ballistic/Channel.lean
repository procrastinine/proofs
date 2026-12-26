import Kpz.Ballistic.Mixture
import Kpz.ThermalCurrent.Compose
import Kpz.ThermalState.BlockFinite

/-!
# The register channel of a random interval

In an isolated one-site interval the Gibbs density is the identity.
Equality of the input and output there forces the joint conjugation
to leave the register matrix unchanged. Thus the commutant of the
gate determines all the fixed points needed for centering.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d m n : ℕ} [NeZero d]
open Kpz.Rows.Finite Kpz.ThermalRegister Kpz.LaxFamily
open scoped MatrixOrder ComplexOrder

/-- No non-scalar observable of the register commutes with the gate. -/
def Simple (R : Gate α d) : Prop :=
  ∀ X : Matrix α α ℂ, Commute R.R (auxHom α _ X) → ∃ z : ℂ, X = z • 1

lemma singleton_commutes {R : Gate α d} (X : Matrix α α ℂ)
    (he : channel R.R 1 X = X) : Commute R.R (auxHom α _ X) := by
  have hs : Quadratic.singleton R X = X := he
  have hh := Quadratic.singleton_square R X
  rw [hs] at hh
  have hz := hn_eq_zero (show hn (vcj R.R X - Quadratic.center (vcj R.R X)) = 0 by nlinarith)
  have he' : trR (vcj R.R X) = X := by
    rwa [channel,LinearMap.comp_apply,contract_eq,map_one,one_mul] at he
  rw [Quadratic.center_apply,he',vcj_apply,sub_eq_zero] at hz
  have ha := congrArg (R.R * ·) hz
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,R.unit_right,one_mul] at ha
  exact ha.symm

def step (η : Bond d) (β : ℝ) (R : Gate α d) (j : ℕ) :
    Module.End ℂ (Matrix α α ℂ) := channel R.Ug (state η β j)

variable (η : Bond d) (β : ℝ) (R : Gate α d)

omit [Nonempty α] in
lemma step_apply (j : ℕ) (X : Matrix α α ℂ) :
    step η β R j X = contract (state η β j) (registerSweep R X (j+1)) := rfl

omit [Nonempty α] in
lemma step_one (j : ℕ) : step η β R j 1 = 1 :=
  channel_one _ R.Ug_unitary.1 (state_normalized _ _ _)

lemma step_norm (j : ℕ) (X : Matrix α α ℂ) : ‖step η β R j X‖ ≤ ‖X‖ :=
  (contract_norm (state_positive _ _ _) (state_normalized _ _ _) _).trans (norm_spin _ _ _)

lemma step_commutes (X : Matrix α α ℂ) (he : step η β R 0 X = X) :
    Commute R.R (auxHom α _ X) := by
  apply singleton_commutes
  rw [step_apply,state_singleton,registerSweep,Gate.Ug_one,Gate.Rg,← thA_conjTranspose,
    ← thA_aux (0 : Fin 1) X,← map_mul,← map_mul,contract_vertex] at he
  rwa [channel,LinearMap.comp_apply,contract_eq,map_one,one_mul]

end Kpz.Ballistic
