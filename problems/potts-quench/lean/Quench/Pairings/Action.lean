module

public import Quench.Pairings.Local
public import Quench.Waves.Bond

/-!
# The exact intertwining of the arrow and matching matrices
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Bethe.Pairings

open Four
open scoped Classical

variable {n m : ℕ}
variable {A : Matching n} {i k : Fin (2*n)} {y z : Arrows n}

variable [NeZero n]

theorem action_state (p : State n) (c : ℝ) (u : Half n) :
    (B n 0 c *ᵥ v p.1 p.2 c) u = ∑ i, contribution p i c u := by
  rw [B,Real.cos_zero,Complex.ofReal_one]
  apply arrowMatrix_action
  · exact fun _ he => contribution_same p c he
  intro i hu w hs
  have he := contribution_swap (u := u) (w := w) p c hs hu
  simpa only [weight,show i=0 ↔ i.val=0 from Fin.ext_iff,one_mul] using he

/-- The action holds at every real twist, including zero loop weight. -/
theorem action (p : Live n) (c : ℝ) :
    B n 0 c *ᵥ v p.val.1 p.val.2 c =
      ∑ i, (wt p.val i c : ℂ) • v (move p i).val.1 (move p i).val.2 c := by
  funext u
  rw [action_state]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,move_val,contribution]

end Quench.Bethe.Pairings
end
