module

public import Quench.Three.Characters.Inversion

/-!
# Common translation phases for the two chiral indices

Grouping the normally convergent series by fractional part produces
four terms. Translation of either argument acts on the same term by
the same phase.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Modular

open Complex FourPhase
open scoped Real

variable {z t : ℂ}

theorem turn_shift (i : Index) (m : ℕ) (z : ℂ) :
    turn (rho i+m) (z+1) = phases.z i * turn (rho i+m) z := by
  have h : turn (rho i+m) 1 = phases.z i := by
    have h₁ : turn (m:ℝ) 1 = 1 := by exact_mod_cast turn_int (m:ℤ)
    rw [turn_add,h₁,mul_one,turn,phases_eq,mul_one,mul_comm]
  rw [← h,turn,turn,turn,← exp_add]
  congr 1
  ring

theorem mode_shift (a : Label) (z t : ℂ) :
    mode a (z+1) t = phases.z a.family * mode a z t ∧
      mode a z (t+1) = phases.z a.family * mode a z t := by
  simp only [mode,Label.chiralL,Label.chiralR,turn_shift]
  constructor <;> ring

def groupMode (i : Index) (a : Label) (z t : ℂ) := if a.family = i then mode a z t else 0

def group (i : Index) (z t : ℂ) := ∑' a, groupMode i a z t

theorem group_summable (i : Index) (hz : 0 < z.im) (ht : 0 < t.im) :
    Summable (fun a => groupMode i a z t) := by
  refine (mode_summable hz ht).norm.of_norm_bounded ?_
  intro a
  unfold groupMode
  split
  · exact le_rfl
  simp

theorem series_group (hz : 0 < z.im) (ht : 0 < t.im) :
    series z t = ∑ i, group i z t := by
  unfold group
  rw [← Summable.tsum_finsetSum (f := fun i a => groupMode i a z t)
    (fun i _ => group_summable i hz ht)]
  simp [groupMode,series]

theorem group_T (i : Index) (z t : ℂ) :
    group i (z+1) t = phases.z i * group i z t ∧ group i z (t+1) = phases.z i * group i z t := by
  unfold group
  rw [← tsum_mul_left]
  constructor <;> refine tsum_congr fun a => ?_
  · by_cases h : a.family = i <;> simp [groupMode,(mode_shift a z t).1,h]
  by_cases h : a.family = i <;> simp [groupMode,(mode_shift a z t).2,h]

theorem series_swap_T (z t : ℂ) : series (z+1) t = series z (t+1) := by
  exact tsum_congr fun a => (mode_shift a z t).1.trans (mode_shift a z t).2.symm

end Quench.Potts.Three.Modular
end
