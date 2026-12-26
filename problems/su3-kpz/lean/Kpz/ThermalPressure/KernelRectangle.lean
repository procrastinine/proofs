import Kpz.ThermalPressure.KernelSpin
import Kpz.ThermalDefect.RectangularSwap
import Kpz.ThermalDefect.RectangularColour

/-!
# Transported spins for rectangular rows

For rectangular representations the spectra, the exchange of registers
and the positive metric are all explicit. Every pair of nontrivial rows
consequently has a holomorphic kernel, at any finite temperature and for
any finite flow in the hierarchy.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Kpz.ThermalDefect Kpz.Profile.Cut Filter
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalState.Fusion Kpz.ThermalDefect.Slots Kpz.Profile
open Kpz.ThermalDefect.Slots.Rectangular Kpz.Profile.Scatter
open Kpz.Profile.Scatter.RectangleModule Kpz.Profile.Scatter.Cell
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology
open scoped InnerProductSpace

namespace Kpz.ThermalPressure.Kernel

variable {n d p : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  (hS : IsDefiningSU S) {site : RowIndex d}
  (D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1))
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {i j : RowIndex d}

/-- The row of a rectangular register over a rectangular physical spin. -/
def rectangleRow (R : RectangleModule ι d (i.1.val+1) (i.2+1)) :
    SpectralRow (square D hS (rank_bound site)) :=
  Channel.row _ (matches_chart R D hS (rank_bound i) (rank_bound site))
    (phases R D hS (rank_bound i) (rank_bound site))

lemma rectangle_reflective (R : RectangleModule ι d (i.1.val+1) (i.2+1)) :
    Reflective (rectangleRow hS D R) := fun u y hy hy' =>
  Channel.conjugate _ (matches_chart R D hS (rank_bound i) (rank_bound site))
    (phases R D hS (rank_bound i) (rank_bound site))
    (matches_chart R R hS (rank_bound i) (rank_bound i))
    (phases R R hS (rank_bound i) (rank_bound i)) (at_zero R hS (rank_bound i)) u y hy.le hy'

include hS in
lemma register_positive (R : RectangleModule ι d (i.1.val+1) (i.2+1)) :
    0 < (unitScale (R.aux S hS (rank_bound i))).cT := by
  have hd : (0:ℝ) < d := by exact_mod_cast NeZero.pos d
  have hf : (unitScale (R.aux S hS (rank_bound i))).cT =
      RectangleModule.traceFactor d (i.1.val+1) (i.2+1) := by
    change (Real.sqrt 2)^2 * (RectangleModule.traceFactor d (i.1.val+1) (i.2+1) / 2) = _
    rw [Real.sq_sqrt (by norm_num)]
    ring
  have hr : (Fusion.ratio d (i.1.val+1) (i.2+1)).re =
      d * RectangleModule.traceFactor d (i.1.val+1) (i.2+1) := by
    suffices Fusion.ratio d (i.1.val+1) (i.2+1) =
        ((d * RectangleModule.traceFactor d (i.1.val+1) (i.2+1) : ℝ) : ℂ) by rw [this,Complex.ofReal_re]
    unfold Fusion.ratio area RectangleModule.traceFactor
    push_cast
    have hc : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
    simp only [div_eq_mul_inv,_root_.mul_inv_rev]
    field_simp
    ring
  have hp := ratio_pos i
  rw [hr] at hp
  rw [hf]
  exact pos_of_mul_pos_right hp hd.le

/-- The transported spins of two rectangular rows on cells of `m` spins. -/
theorem rectangle_kernel (R : RectangleModule ι d (i.1.val+1) (i.2+1))
    (W : RectangleModule κ d (j.1.val+1) (j.2+1)) {m : ℕ} [NeZero m] {c : Flows}
    (hc : width c + 1 ≤ m)
    (g : GibbsLimit ((square D hS (rank_bound site)).cellEnergy hc) 1)
    {v w : Fin n → ℝ} (hv : v ≠ 0) (hw : w ≠ 0) :
    ∃ (X : ℝ → g.PhysicalCut (cellSpin ((spin hS D).act v) m))
      (Y : ℝ → g.PhysicalCut (cellSpin ((spin hS D).act w) m)),
      (∀ u, Realizes (cellGate (rowGate (rectangleRow hS D R) u) m)
        ((unitScale (R.aux S hS (rank_bound i))).act v) (X u)) ∧
      (∀ u, Realizes (cellGate (rowGate (rectangleRow hS D W) u) m)
        ((unitScale (W.aux S hS (rank_bound j))).act w) (Y u)) ∧
      Nonempty (StripKernel fun x y => ⟪(X x).transported,(Y y).transported⟫_ℂ) := by
  have hn := spin_count hS
  have hp := spin_positive hS D
  have hv₀ := (spin hS D).act_ne_zero hp v hv
  have hw₀ := (spin hS D).act_ne_zero hp w hw
  choose X hX _ using fun u => Channel.physical_cut
    (matches_chart R D hS (rank_bound i) (rank_bound site))
    (phases R D hS (rank_bound i) (rank_bound site)) hn (register_positive hS R) hp hc g hv₀ u
  choose Y hY _ using fun u => Channel.physical_cut
    (matches_chart W D hS (rank_bound j) (rank_bound site))
    (phases W D hS (rank_bound j) (rank_bound site)) hn (register_positive hS W) hp hc g hw₀ u
  obtain ⟨F,_⟩ := spin_kernel (matches_chart R D hS (rank_bound i) (rank_bound site))
    (phases R D hS (rank_bound i) (rank_bound site))
    (matches_chart W D hS (rank_bound j) (rank_bound site))
    (phases W D hS (rank_bound j) (rank_bound site))
    (matches_chart R W hS (rank_bound i) (rank_bound j))
    (phases R W hS (rank_bound i) (rank_bound j))
    (rectangle_reflective hS D R) (rectangle_reflective hS D W)
    hn (register_positive hS R) (register_positive hS W) hp hc g hv₀ hw₀ hX hY
  exact ⟨X,Y,hX,hY,⟨F⟩⟩

end Kpz.ThermalPressure.Kernel
