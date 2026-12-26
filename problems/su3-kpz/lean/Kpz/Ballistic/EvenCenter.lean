import Kpz.Ballistic.EvenPass
import Kpz.Ballistic.Jet

/-!
# Centering on the even register subspace

When the joint gate respects parity, it is enough to exclude
non-scalar fixed points of the singleton on even matrices.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.LaxFamily Kpz.Rows Kpz.Setting Kpz.CurrentBound Kpz.ThermalState
open Kpz.ThermalState.Block Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalCurrent
open scoped Matrix.Norms.L2Operator Topology InnerProductSpace ComplexConjugate Kronecker

namespace Kpz.Ballistic

variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {d m n : ℕ} [NeZero d]
open Kpz.ThermalDefect Kpz.Yangian
variable {η : Bond d} {β : ℝ} {ψ q : One d} {X E : Term α d} {b : Bool}
variable {R : Gate α d} {Q P : Matrix α α ℂ}
variable {g : One d} {τ : Matrix α α ℂ}

/-- A version of the even commutant test which also makes sense for the
first coefficient of a gate. -/
def Detects (τ : Matrix α α ℂ) (X : Term α d) : Prop :=
  ∀ A : Matrix α α ℂ, Commute A τ → Commute X (auxHom α _ A) → ∃ z : ℂ, A = z • 1

def EvenSimple (τ : Matrix α α ℂ) (R : Gate α d) : Prop := Detects τ R.R

omit [Nonempty α] in
lemma EvenSimple.admits (h : EvenSimple τ R) (hg : gᴴ = g) (hs : g * g = 1)
    (he : Commute η.h (tp g)) (ht : τᴴ = τ)
    (hr : Commute R.R (τ ⊗ₖ g)) (hx : Commute X (τ ⊗ₖ g)) (β : ℝ) :
    Admits η β R (passSum R X) := by
  let U : Submodule ℂ (Matrix α α ℂ) :=
    { carrier := {Z | Commute Z τ}
      zero_mem' := Commute.zero_left _
      add_mem' := fun ha hb => Commute.add_left ha hb
      smul_mem' := fun a _ ha => Commute.smul_left ha a }
  refine ⟨U,Commute.one_left _,?_,?_,h⟩
  · intro j A ha
    rw [step_apply,registerSweep,← R.Uk_eq_Ug]
    have hm := Parity.prefix_pass hr (j+1) (j+1)
    exact Parity.reduce hs (Parity.block hg hs he β j)
      (((Parity.adjoint hg ht hm).mul_left (Parity.aux _ ha)).mul_left hm)
  · intro j
    exact Parity.reduce hs (Parity.block hg hs he β j) (Parity.sum hg ht hr hx _)

omit [Nonempty α] in
lemma Jet.of_even (J : Jet η R) (h : EvenSimple τ R) (hg : gᴴ = g) (hs : g * g = 1)
    (he : Commute η.h (tp g)) (ht : τᴴ = τ) (hc : Commute ψ g) (hq : Commute Q τ)
    (hr : Commute R.R (τ ⊗ₖ g)) (hx : Commute (J.C false) (τ ⊗ₖ g)) :
    J.Sufficient ψ Q := by
  intro hp β
  have hb := Parity.field hg hs he hc hp β
  exact ⟨h.admits hg hs hb ht hr hx 1,h.admits hg hs hb ht hr (Parity.aux _ hq) 1⟩

end Kpz.Ballistic
