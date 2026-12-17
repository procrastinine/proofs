import Kpz.ThermalCells.ProjectedDerivatives

/-!
# A local slide for every member of the regular hierarchy

Only two successive cells are used. Differentiate the interchange
identity in the first cell and use the undifferentiated identity in
the second. The auxiliary factors disappear from the coefficients
by regularity of the fundamental row.
-/

noncomputable section

open Fin.NatCast
open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open scoped Matrix.Norms.Operator Kronecker

namespace Kpz.Yangian.Cells

open Periodic

namespace Displacement

variable {α : Type} [Fintype α] [DecidableEq α]
variable {N d L m n r : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {Q : RationalSquare V}

    {R : Gate α d} {K : ℝ → PairM α (Fin d)}

variable [NeZero m] [NeZero d]

omit [NeZero d] in
lemma bulk_fixed (h : Intertwines Q R K) (z : ℝ) :
    Ad (auxiliary K m 2 z)ᴴ (bulk α Q m n z) = bulk α Q m n z := by
  apply Ad_fixed
  · rw [conjTranspose_conjTranspose]
    exact h.aux_unit ..
  · rw [auxiliary,conjTranspose_auxHom]
    exact aux_site_comm _ _

lemma boundary_fixed (z : ℝ) :
    Ad (probe α Q m (1 : Fin 2) z) (boundary Q K m 0 z) = boundary Q K m 0 z := by
  apply Ad_fixed (probe_unit _ _)
  exact (disjoint_cells (show (0:Fin 2) ≠ 1 by decide) _ _).symm

theorem Intertwines.double (h : Intertwines Q R K) (m : ℕ) [NeZero m] (z : ℝ) :
    let M := probe (L := 2) α Q m
    let S := sweep (L := 2) R m
    let T := source (auxiliary K m 2) z
    let D := velocity (M (0 : Fin 2)) z
    Ad (S (1 : Fin 2) * S 0) (Ad (M 1 z) D + Ad (M 1 z) (Ad (M 0 z) T)) =
      Ad (S 1) (Ad (M 1 z) T) + Ad (auxiliary K m 2 z)ᴴ (Ad (M 1 z) D) := by
  exact two_cells (h.aux_unit m 2 z) (sweep_unit R m 1) (h.cell 1 z)
    (far (by decide) z) (far_velocity (by decide) z) (h.local_slide 0 z)

/-- Taylor coefficients of a single displacement law, with no hypothesis
on the type of the physical Lie algebra or on the auxiliary decomposition. -/
theorem Intertwines.coefficient (h : Intertwines Q R K) (hn : n+2 ≤ m) :
    Ad (sweep R m (1 : Fin 2) * sweep R m 0)
      (iteratedDeriv n (bulk α Q m n) 0 +
        iteratedDeriv n (boundary Q K m (0 : Fin 2)) 0) =
    Ad (sweep R m (1 : Fin 2)) (iteratedDeriv n (boundary Q K m (1 : Fin 2)) 0) +
      iteratedDeriv n (bulk α Q m n) 0 := by
  have hp (i : Fin 2) : Smooth (probe α Q m i) := probe_smooth i
  have hs := smooth_source (h.aux_smooth m 2)
  exact jet _ _ (hp 1) (smooth_star (h.aux_smooth m 2))
    (smooth_Ad (hp 1) (smooth_velocity (hp 0))) (smooth_Ad (hp 0) hs)
    (smooth_Ad (hp 1) hs) smooth_bulk (smooth_boundary h 0)
    (smooth_boundary h 1) (physical_bulk hn) (physical_edge h 0 hn)
    (physical_edge h 1 hn) boundary_fixed (bulk_fixed h) (h.double m)

end Displacement
end Kpz.Yangian.Cells
