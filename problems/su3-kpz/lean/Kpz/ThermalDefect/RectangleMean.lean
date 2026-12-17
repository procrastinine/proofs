import Kpz.ThermalDefect.RectangleProduct

/-!
The trace equation for one physical rectangle follows from the single-register
restrictions.  The scalar parts are retained here so that even the equations
at zero width and at the two extreme heights follow from the same formula.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary
open Kpz.ThermalState Kpz.Rows.Finite Filter
open scoped Matrix.Norms.Operator ContDiff Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalDefect

variable {d n : ℕ} [NeZero d] {ι κ μ : Type}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]
  {X : Term ι d} {Y : Term κ d} {Z : Term μ d}

open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy
variable {N m : ℕ} [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
    {Q : RationalSquare V} {c : Flows}

variable {F : ℝ → Term ι d} {H : ℝ → Term κ d}

open Kpz.Profile.Cut.Jet


open Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell Kpz.Profile.Scatter
open Kpz.ThermalState.Fusion
variable {k a s b : ℕ} [NeZero k] {site i : RowIndex k}
namespace Slots


namespace PhysicalFamily

variable (D : PhysicalFamily Q site) {T : AtomTable}


def siteMeans (site : RowIndex k) (T : AtomTable) :=
  Fusion.shifted site (tableMeans T) (fun _ _ => 0)

variable {D} {z w : ℂ}

omit [NeZero d] [NeZero k] in
lemma spectrum.single (h : D.spectrum T) (a s : ℕ) (hz : z.re ≠ 0) :
    Complex.I * (ntr (tangent (D.row a s).U z) + logs site a s z) =
      siteMeans site T a s z := by
  rw [mul_add,(h a s).mean (.inl hz),logs,slotLog_mean _ _ _ _ hz]
  simp only [siteMeans,Fusion.shifted,add_zero,tableMeans,topMean]

omit [NeZero k] in
lemma spectrum.pair (h : D.spectrum T) (a s c r : ℕ) (hz : z.re ≠ 0) (hw : w.re ≠ 0) :
    Complex.I * (ntr (pairValue (D.row a s) (D.row c r) z w) +
      (logs site a s z + logs site c r w)) = siteMeans site T a s z + siteMeans site T c r w := by
  rw [pairValue,incoming_mean ((h c r).regular (.inl hw)).1,← h.single a s hz,← h.single c r hw]
  ring

theorem spectrum.traceRelation (h : D.spectrum T) : TraceRelation k (siteMeans site T) where
  interior a n z hz := by
    let i : RowIndex k := (a,n)
    have e := TraceSplit.logAt (D.decomposition i) (h.same_log i hz)
      (h.vertical_log i hz) (h.horizontal_log i hz)
    have hp : (z+tip).re ≠ 0 := by simpa [tip] using hz
    have hm : (z-tip).re ≠ 0 := by simpa [tip] using hz
    simp only [rows] at e
    rw [h.pair _ _ _ _ hp hm,h.pair _ _ _ _ hz hz,h.pair _ _ _ _ hz hz] at e
    simpa only [i,shiftedSum,add_comm] using e
  bottom a z hz := by
    have hb (c : ℕ) (w : ℂ) (hw : w.re ≠ 0) :=
      h.boundary c 0 (.inr (.inr rfl)) (.inl hw)
    simp only [shiftedSum,siteMeans,Fusion.shifted,add_zero,
      hb _ (z+tip) (by simpa [tip] using hz),hb _ (z-tip) (by simpa [tip] using hz),
      hb _ z hz,zero_add]
    exact bottom_scalar _ _ _ _
  side a n ha z hz := by
    have hb (s : ℕ) (w : ℂ) (hw : w.re ≠ 0) :=
      h.boundary a s (by omega) (.inl hw)
    simp only [shiftedSum,siteMeans,Fusion.shifted,add_zero,
      hb _ (z+tip) (by simpa [tip] using hz),hb _ (z-tip) (by simpa [tip] using hz),
      hb _ z hz,zero_add]
    exact horizontal_scalar _ _ _ _ _

theorem spectrum.sourceModel (h : D.spectrum T) : SourceModel site T (fun _ _ => 0) :=
  ⟨h.table,h.traceRelation⟩

end PhysicalFamily
end Slots
end Kpz.ThermalDefect
