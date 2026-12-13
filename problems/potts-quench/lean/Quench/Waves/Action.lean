module

public import Quench.Waves.Local
public import Quench.Waves.Bond

/-!
# From the coordinate equations to the finite matrix eigenvector
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Bethe

open Four
open scoped Classical

variable {n : ℕ}
namespace Packet

variable {D : Packet n} {d t : ℂ}


variable [NeZero n]

def twist (t : ℂ) (b : Bit) := if b=1 then t⁻¹ else t

/-- The finite eigenvalue equation holds even if the formula gives the zero vector. -/
theorem Law.eigen (h : D.Law d t) :
    arrowMatrix n d (twist t) *ᵥ D.wave = D.energy d • D.wave := by
  funext y
  have hr (i : Fin (2*n)) : i = finRotate (2*n) (prev i) :=
    ((finRotate _).apply_symm_apply i).symm
  have ha : (arrowMatrix n d (twist t) *ᵥ D.wave) y =
      ∑ i, D.bond d y.val (prev i) i := by
    apply arrowMatrix_action
    · exact fun i he => h.blocked (hr i) he
    intro i hu z hs
    exact h.opened (hr i) hu hs
  rw [ha,← Equiv.sum_comp (finRotate (2*n)) (fun i => D.bond d y.val (prev i) i)]
  simp only [prev,Equiv.symm_apply_apply,bond_sum,Pi.smul_apply,smul_eq_mul,wave]

theorem twist_phase (c : ℝ) : twist (seamPhase c 0) = seamPhase c := by
  funext b
  rcases bit b with rfl|rfl
  · simp [twist]
  simp [twist,seamPhase,Complex.exp_neg]

theorem Law.critical {γ c : ℝ} (h : D.Law (Real.cos γ) (seamPhase c 0)) :
    B n γ c *ᵥ D.wave = D.energy (Real.cos γ) • D.wave := by
  rw [B,← twist_phase]
  exact h.eigen

end Packet

end Quench.Bethe
end
