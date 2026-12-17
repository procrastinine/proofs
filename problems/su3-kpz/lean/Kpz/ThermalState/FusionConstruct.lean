import Kpz.ThermalState.FusionSeed

/-!
# Generating all rectangular sources from the fundamental solution
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


namespace Resolvent

private def column (d : ℕ) : ℕ → Layers d
  | 0 => 0
  | 1 => seed d
  | b+2 => each (across d) (column d (b+1)) -
      (area d (b+1))⁻¹ • each (lateral d) (column d (b+1)) - column d b

private theorem column_spec (d b : ℕ) (hb : b < d) :
    BoundedBelow (column d b) ∧ equation d (column d b) = point d b 1 := by
  induction b using Nat.twoStepInduction with
  | zero =>
    rw [column,map_zero,point_zero_height]
    exact ⟨⟨0,fun _ _ => Supported.zero _⟩,rfl⟩
  | one =>
    rw [column]
    exact ⟨seed_bounded _,equation_seed _⟩
  | more b h₀ h₁ =>
    obtain ⟨h₀,e₀⟩ := h₀ (by omega)
    obtain ⟨h₁,e₁⟩ := h₁ (by omega)
    rw [column]
    refine ⟨(h₁.across.sub (h₁.lateral.smul _)).sub h₀,?_⟩
    let a : Jet.Plane d := ⟨b,by omega⟩
    have ha : area d (b+1) = (amplitude a:ℂ) := area_eq a
    rw [map_sub,map_sub,map_smul,across_equation,lateral_equation,e₀,e₁,ha,
      point_height a]
    exact add_sub_cancel_left _ _

private def row (d b : ℕ) : ℕ → Layers d
  | 0 => 0
  | 1 => if b < d then column d b else 0
  | m+2 => each (across d) (row d b (m+1)) +
      (size d m:ℂ)⁻¹ • each (lateral d) (row d b (m+1)) -
      point d b (m+1) - row d b m

private theorem row_spec (d b m : ℕ) :
    BoundedBelow (row d b m) ∧ equation d (row d b m) = point d b m := by
  induction m using Nat.twoStepInduction with
  | zero =>
    rw [row,map_zero,point_zero_width]
    exact ⟨⟨0,fun _ _ => Supported.zero _⟩,rfl⟩
  | one =>
    rw [row]
    split
    · exact column_spec _ _ ‹_›
    · refine ⟨⟨0,fun _ _ => Supported.zero _⟩,?_⟩
      rw [map_zero]
      funext n a
      exact (ite_eq_right (by omega : ¬(a.val+1 = b ∧ n+1=1))).symm
  | more m h₀ h₁ =>
    rw [row]
    refine ⟨((h₁.1.across.add (h₁.1.lateral.smul _)).sub
      (point_bounded _ _ _)).sub h₀.1,?_⟩
    rw [map_sub,map_sub,map_add,map_smul,across_equation,lateral_equation,h₀.2,h₁.2,
      point_width]
    exact add_sub_cancel_left _ _

def canonical (d : ℕ) : Resolvent d where
  value := row d
  bounded b m := (row_spec _ b m).1
  solves b m := (row_spec _ b m).2

end Resolvent

theorem LaplaceData.identify {X : Layers d} {M : Means} {b m : ℕ}
    (h : LaplaceData X M b m) (he : TraceRelation d M) :
    weighted X = (Resolvent.canonical d).value b m :=
  equation_unique h.bounded ((Resolvent.canonical d).bounded _ _)
    ((h.solves he).trans ((Resolvent.canonical d).solves _ _).symm)

end Kpz.ThermalState.Fusion
