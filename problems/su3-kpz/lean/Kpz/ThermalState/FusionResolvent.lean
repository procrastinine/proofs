import Kpz.ThermalState.FusionPoint

/-!
# Recursions in the dimensions of the physical rectangle
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


/-- A family of Green functions, one for each physical source. -/
structure Resolvent (d : ℕ) where
  value : ℕ → ℕ → Layers d
  bounded : ∀ b m, BoundedBelow (value b m)
  solves : ∀ b m, equation d (value b m) = point d b m

namespace Resolvent

variable (R : Resolvent d)

lemma unique (Q : Resolvent d) : R = Q := by
  have h : R.value = Q.value := funext fun b => funext fun m =>
    equation_unique (R.bounded b m) (Q.bounded b m)
      ((R.solves b m).trans (Q.solves b m).symm)
  cases R;cases Q;congr

lemma width_zero (b : ℕ) : R.value b 0 = 0 :=
  equation_unique (R.bounded _ _) ⟨0,fun _ _ => Supported.zero _⟩
    (by rw [R.solves,point_zero_width,map_zero])

lemma height_zero (m : ℕ) : R.value 0 m = 0 :=
  equation_unique (R.bounded _ _) ⟨0,fun _ _ => Supported.zero _⟩
    (by rw [R.solves,point_zero_height,map_zero])

theorem height_step (b : Jet.Plane d) (m : ℕ) :
    R.value (b.val+2) m =
      each (across d) (R.value (b.val+1) m) -
      (amplitude b:ℂ)⁻¹ • each (lateral d) (R.value (b.val+1) m) -
      R.value b.val m := by
  have hh := R.bounded (b.val+1) m
  refine equation_unique (R.bounded _ _) ?_ ?_
  · exact ((hh.across.sub (hh.lateral.smul _)).sub (R.bounded _ _))
  rw [R.solves,map_sub,map_sub,map_smul,across_equation,lateral_equation,
    R.solves,R.solves,point_height]
  abel

theorem width_step (b m : ℕ) :
    R.value b (m+2) =
      each (across d) (R.value b (m+1)) +
      (size d m:ℂ)⁻¹ • each (lateral d) (R.value b (m+1)) -
      point d b (m+1) - R.value b m := by
  have hh := R.bounded b (m+1)
  refine equation_unique (R.bounded _ _) ?_ ?_
  · exact (((hh.across.add (hh.lateral.smul _)).sub (point_bounded _ _ _)).sub
      (R.bounded _ _))
  rw [R.solves,map_sub,map_sub,map_add,map_smul,across_equation,lateral_equation,
    R.solves,R.solves,point_width]
  abel

end Resolvent

end Kpz.ThermalState.Fusion
