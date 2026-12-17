import Kpz.ThermalDefect.RectangularFamily
import Kpz.ThermalPressure.Rectangles

/-!
# The uniform width bound and the physical trace normalization

For a fixed site the depth of a probe is bounded independently
of its width. Its spin variance gives the same coefficient for
every rectangular probe and every generator.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.Profile Kpz.Profile.Scatter
open Kpz.Profile.Scatter.Sectors Kpz.ThermalState.Fusion
open Kpz.ThermalPressure Kpz.Profile.Cut Kpz.CurrentBound

namespace Kpz.ThermalDefect.Slots.Rectangular

variable {n d p a s b m : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  (B : RectangleModule (Fin p) d b m) (hS : IsDefiningSU S) (hb : b ≤ d)
open Kpz.ThermalPressure Kpz.ThermalHierarchy Kpz.Profile.Scatter.Cell
open Kpz.Profile.Scatter.RectangleModule

variable {site : RowIndex d}
  (D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1))
  (F : PhysicalFamily (square D hS (rank_bound site)) site)

def probe (i : RowIndex d) :=
  unitScale ((F.rep (i.1.val+1) (i.2+1) (rank_bound i)).aux S hS (rank_bound i))

def budget (site : RowIndex d) := d*(site.2+1)+((site.2+1)+d)

lemma charts (hc : Canonical hS D F) (i : RowIndex d) :
    Chart (F.rows i) (probe hS D F i) i (budget site) := by
  let R := F.rep (i.1.val+1) (i.2+1) (rank_bound i)
  refine Chart.of_weights (F.rows i)
    (data R D hS (rank_bound i) (rank_bound site)) (heights R D hS _ _) ?_
    (peak R D hS _ _) (hc _ _ (rank_bound i))
  exact (Nat.mul_le_mul_right _ (axis_count _ _ _)).trans (Nat.le_add_right _ _)

lemma probe_swap (i : RowIndex d) : SwapChart (probe hS D F i) :=
  swap_chart _ hS (rank_bound i)

def factor (d : ℕ) : ℂ := ((d:ℝ)/((d:ℝ)^2-1):ℝ)

lemma normalization (i : RowIndex d) :
    (traceFactor d (i.1.val+1) (i.2+1) : ℂ) = (variance i : ℂ) * factor d := by
  unfold factor
  rw [← Complex.ofReal_mul]
  congr 1
  have hd : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have ht : (d:ℝ)^2 - 1 ≠ 0 := by
    have h : (2:ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by have := i.1.isLt;omega)
    nlinarith
  unfold traceFactor variance Kpz.ThermalState.Fusion.amplitude Kpz.ThermalState.Fusion.width height
  push_cast
  field_simp
  ring

lemma probe_trace (i : RowIndex d) (j l : Fin n) :
    ntr ((probe hS D F i).T j * (probe hS D F i).T l) =
      if j=l then (variance i:ℂ) * factor d else 0 := by
  rw [(probe hS D F i).trace_orth,← normalization]
  have he : (probe hS D F i).cT = traceFactor d (i.1.val+1) (i.2+1) := by
    change (Real.sqrt 2)^2 * (traceFactor d (i.1.val+1) (i.2+1) / 2) = _
    rw [Real.sq_sqrt (by norm_num)]
    ring
  rw [he]

end Kpz.ThermalDefect.Slots.Rectangular
