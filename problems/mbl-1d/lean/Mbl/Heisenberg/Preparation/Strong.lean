module

public import Mbl.Heisenberg.Preparation.Data
public import Mbl.Heisenberg.Preparation.Atlas
public import Mbl.Heisenberg.Preparation.Parameters
public import Mbl.Heisenberg.Preparation.Scales
public import Mbl.Heisenberg.Collar.Reduction
public import Mbl.Heisenberg.Assembly.Regularity
public import Mbl.Heisenberg.Assembly.Pivot

/-!
# From the microscopic chain to the initial interaction

In units of W, the exact Hamiltonian has the prescribed diagonal
part and error. Both vary slowly when the fields stay in a single
mesh cell with fixed cut choices.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory Mbl.Intervals Mbl.Probability.Front MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace Rotation

namespace Windows.System

variable {b : Grid} {w : Windows b} {u : ℝ} {r : ℕ} {mesh : Mesh u r}
    (D : w.System u mesh)

theorem prepared {T : ℝ} (hr : 1 ≤ r) (ht : w.t = 10*r)
    (hT : T ≤ (r:ℝ)*Real.log u) (hm : corePower r ≤ w.m) :
    Prepared D.data (u^4096) T D.K D.Q where
  initial _ h := D.data_initial h
  fault_local := D.fault_local
  fault_bound := D.fault_bound hr ht hT
  mesh_measurable _ _ := mesh.measurable
  mesh_count i _ := D.mesh_count i
  tag_local k _ := D.tag_local k
  tag_count k _ := D.tag_count k
  E_local := D.E_local D.choice D.choice_local
  P_local := D.P_local D.choice D.choice_local
  E_support k hk ω := D.E_support (D.choice ω) k hk ω
  P_support k hk ω := D.P_support (D.choice ω) k hk ω
  P_selfAdjoint k hk ω := D.P_selfAdjoint (D.choice ω) k hk ω
  P_commute k hk ω := D.P_commute (D.choice ω) k hk ω
  P_bound k _ ω _ := D.P_bound (D.choice ω) k ω
  regularity := by
    intro k hk x y hx hy he a ha hd
    obtain ⟨hx₁,hx₂⟩ := D.good_of_not_fault hx
    obtain ⟨hy₁,hy₂⟩ := D.good_of_not_fault hy
    have hc := D.choices_eq he
    rw [← hc] at hy₁ hy₂
    change (∀ s, |D.E (D.choice x) k x s-D.E (D.choice y) k y s| ≤ _) ∧
      ‖D.P (D.choice x) k x - D.P (D.choice y) k y‖ ≤ _
    rw [← hc]
    exact D.regularity (D.choice x) k hk x y hm hx₁ hx₂ hy₁ hy₂ he.1 a ha hd
  pivot := by
    intro s t i j k hi hst
    obtain ⟨p,hp,hh⟩ := D.pivot D.choice D.choice_local s t i j k hi hst
    refine ⟨p,hp,fun x hx => ?_⟩
    obtain ⟨hl,hb⟩ := hh x (fun _ _ h₁ h₂ => D.good_at_cell hx h₁ h₂)
    exact ⟨hl,fun y hy he _ => hb y (fun _ _ h₁ h₂ => D.good_at_cell hy h₁ h₂)
      he.1 (D.choices_eq he)⟩

end Windows.System

namespace Start

/-- One field mesh works for every core, every choice of the control
spins and every cell in the interval. -/
theorem Admissible.starts {C W T u : ℝ} {r : ℕ}
    (h : Admissible C W T u r) : Starts C W T := by
  refine ⟨length r,regularity r u,precision r u,length_pos h.rank,h.cells,h.regular,
    h.precision_le,?_⟩
  intro b hB _
  let w : Windows b :=
    ⟨middle r,10*r,(CoreProblem.degree_pos r).trans (middle_le _),
      by have := h.rank; omega,hB⟩
  obtain ⟨mesh⟩ := mesh_exists r (by linarith [h.large] : 4 ≤ u)
  obtain ⟨D⟩ := w.exists_system h.rank h.large (hB.symm ▸ h.size) h.power mesh
    Collar.clean_reduction core_estimate
  rw [h.model]
  exact ⟨D.data,D.prepared h.rank rfl h.trials (middle_le r)⟩

theorem eventually_starts (C : ℝ) : ∀ᶠ W : ℝ in Filter.atTop,
    Starts C W (coefficient * Real.log W * Real.log (Real.log W)) := by
  filter_upwards [eventually_available C] with W h
  obtain ⟨_,_,hh⟩ := h
  exact hh.starts

end Start

end Rotation

end Mbl.Heisenberg
