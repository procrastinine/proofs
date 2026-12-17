import Kpz.Yangian.LieScale
import Kpz.Profile.ScatterZof

/-!
# Permutations and rectangular gates in the same normalization

Start with the fundamental spin matrices of tracial exchange. The
change to a trace orthonormal basis gives the required coupling for
the fundamental pair and for every auxiliary rectangle.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.Profile Kpz.Profile.Scatter
open scoped Kronecker

namespace Kpz.ThermalDefect.Slots

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n k a s : ℕ}
  [NeZero k] {S : Kpz.LaxFamily.Setting n k}

omit [NeZero k] in
lemma fundamental_shift (hS : IsDefiningSU S) :
    CasimirShift (unitScale S.V) (unitScale S.V) swapM := by
  refine ⟨1/(k:ℂ), ?_⟩
  rw [pairX_unitScale, pairX]
  ext ⟨i,j⟩ ⟨u,v⟩
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.one_apply]
  simp only [swapM,of_apply,Matrix.kronecker_apply,smul_eq_mul,Prod.mk.injEq,
    hS.completeness i u j v]
  simp only [eq_comm (a:=u) (b:=j)]
  ring

lemma rectangle_shift (hS : IsDefiningSU S) (R : RectangleModule ι k a s)
    (ha : a ≤ k) :
    CasimirShift (unitScale (R.aux S hS ha)) (unitScale S.V) (flatten R.centered) := by
  refine ⟨↑((a:ℝ) * s / k - (s - (a:ℝ)) / 2), ?_⟩
  rw [pairX_unitScale,← R.zof S hS ha,Zof,pairX]
  norm_num

end Kpz.ThermalDefect.Slots
