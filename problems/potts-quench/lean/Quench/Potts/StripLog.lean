module

public import Quench.Potts.StripWindow
public import Quench.Potts.AnalyticBranch

/-!
# A single branch on an open zero-free rectangle
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts

open Real Set

namespace RowLine

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n : ℕ} {l Y : ℝ}
  {L : RowLine C (finRotate n)} {P : Bulk l}

def tube (Y : ℝ) := window (-(1/4)) (5/4) Y

def middle (Y : ℝ) := {z : ℂ | 1/4 ≤ z.re ∧ z.re ≤ 3/4 ∧ -Y < z.im ∧ z.im < Y}

theorem middle_convex : Convex ℝ (middle Y) :=
  (convex_halfSpace_ge Complex.reLm.isLinear _).inter
    ((convex_halfSpace_le Complex.reLm.isLinear _).inter
      ((convex_halfSpace_gt Complex.imLm.isLinear _).inter
        (convex_halfSpace_lt Complex.imLm.isLinear _)))

theorem middle_centre (h : 0 < Y) : (1/2:ℂ) ∈ middle Y :=
  ⟨(window_centre h).1.le, (window_centre h).2.1.le, (window_centre h).2.2⟩

def side (Y : ℝ) := window (-(1/4)) (1/4) Y

/-- The logarithm of the squared eigenvalue after removing its translation phase.
The value at the centre uses the principal determination. -/
structure LogRow (L : RowLine C (finRotate n)) (P : Bulk l) (Y : ℝ) where
  H : L.Window P Y
  g : ℂ → ℂ
  analytic : AnalyticOnNhd ℂ g (tube Y)
  value : ∀ z ∈ tube Y, Complex.exp (g z) = L.twice P z
  centre : g (1/2) = Complex.log (L.twice P (1/2))

theorem middle_sub : middle Y ⊆ tube Y := fun _ hz =>
  ⟨lt_of_lt_of_le (by norm_num) hz.1,lt_of_le_of_lt hz.2.1 (by norm_num),hz.2.2⟩

theorem Window.log_row (H : L.Window P Y) : Nonempty (L.LogRow P Y) := by
  obtain ⟨g,hg,hv,hc⟩ := Branch.exists_log (U := tube Y) window_open window_convex
    (fun _ h => L.twice_analytic P H.extend (window_wide h)) (fun _ h => H.twice_ne h)
      (middle_sub (middle_centre H.height))
  exact ⟨⟨H,g,hg,hv,hc⟩⟩

end RowLine

end Quench.Potts
end
