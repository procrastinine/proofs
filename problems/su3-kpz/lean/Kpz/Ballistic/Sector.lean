import Kpz.Ballistic.Channel

/-!
# Centering in an invariant subspace

The Poisson equation only needs to be solved in a subspace of the
register matrices. For a graded chain we will take the matrices
that preserve parity.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d m n : ℕ} [NeZero d]
open Kpz.Rows.Finite
variable {R : Gate α d} {D : ∀ n, Joint α d n}
    (η : Bond d) (β : ℝ)

def single (D : ∀ n, Joint α d n) (j : ℕ) := contract (state η β j) (D (j+1))

def Admits (R : Gate α d) (D : ∀ n, Joint α d n) : Prop :=
  ∃ U : Submodule ℂ (Matrix α α ℂ), 1 ∈ U ∧
    (∀ j X, X ∈ U → step η β R j X ∈ U) ∧ (∀ j, single η β D j ∈ U) ∧
    (∀ X, X ∈ U → Commute R.R (auxHom α _ X) → ∃ z : ℂ, X = z • 1)

omit [Nonempty α] in
lemma Simple.admits (h : Simple R) (D : ∀ n, Joint α d n) : Admits η β R D :=
  ⟨⊤,Submodule.mem_top,fun _ _ _ => Submodule.mem_top,fun _ => Submodule.mem_top,fun X _ => h X⟩

end Kpz.Ballistic
