import Kpz.ThermalDefect.SlotFamily

/-!
# The simultaneous decomposition for a rectangular family

The top-normalized spectral rows are multiplied by their individual
top polynomials. On the physical copy these products are restrictions
of the two-register pencils.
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

def same (i : RowIndex k) :=
  D.copy.read (shifted (D.rep (i.1.val+1) (i.2+1) (Cell.height_lt i.1).le) 1)

def horizontalPair (i : RowIndex k) :=
  D.copy.read (pencilMatrix
    ((D.rep (i.1.val+1) (i.2+2) (Cell.height_lt i.1).le).tensorPencil
      (D.rep (i.1.val+1) i.2 (Cell.height_lt i.1).le)))

def verticalPair (i : RowIndex k) :=
  D.copy.read (pencilMatrix
    ((D.rep (i.1.val+2) (i.2+1) (Cell.height_lt i.1)).tensorPencil
      (D.rep i.1.val (i.2+1) (Nat.le_trans (Nat.le_succ _) (Cell.height_lt i.1).le))))

omit [NeZero k] in
lemma weight (i : RowIndex k) : base i = verticalWeight k (i.1.val+1) (i.2+1) := by
  simp [Fusion.base,Cell.branch,Cell.height,Fusion.width,verticalWeight]

omit [NeZero d] in
theorem decomposition (i : RowIndex k) :
    TraceSplit (D.same i) (D.verticalPair i) (D.horizontalPair i) (base i) := by
  rw [weight]
  exact physical_trace (D.rep (i.1.val+1) (i.2+1) (Cell.height_lt i.1).le)
    (Nat.succ_pos _) (Cell.height_lt i.1) (Nat.succ_pos _)
    (D.rep _ _ (Cell.height_lt i.1).le) (D.rep _ _ (Cell.height_lt i.1).le)
    (D.rep _ _ (Cell.height_lt i.1)) (D.rep _ _ (Nat.le_trans (Nat.le_succ _) (Cell.height_lt i.1).le))
    D.copy.p D.copy.j

def pairValue (A B : SpectralRow Q) (z w : ℂ) : Term (A.Aux × B.Aux) d :=
  incoming (tangent A.U z) (B.U w) (tangent B.U w)

def logs (site : RowIndex k) (a s : ℕ) :=
  slotLog a s (site.1.val+1) (site.2+1)

variable {D} {z : ℂ}

omit [NeZero d] [NeZero k] in
theorem spectrum.same_log (h : D.spectrum T) (i : RowIndex k) (hz : z.re ≠ 0) :
    LogAt (D.same i) z (pairValue (D.rows i) (D.rows i) (z+tip) (z-tip))
      (logs site (i.1.val+1) (i.2+1) (z+tip) + logs site (i.1.val+1) (i.2+1) (z-tip)) :=
  (D.restriction _ _ (Cell.height_lt i.1).le).edge_rate hz
    ((h _ _).regular (Or.inl (by simpa [tip] using hz)))
    ((h _ _).regular (Or.inl (by simpa [tip] using hz)))

omit [NeZero d] [NeZero k] in
theorem spectrum.horizontal_log (h : D.spectrum T) (i : RowIndex k) (hz : z.re ≠ 0) :
    LogAt (D.horizontalPair i) z
      (pairValue (D.row (i.1.val+1) (i.2+2)) (D.row (i.1.val+1) i.2) z z)
      (logs site (i.1.val+1) (i.2+2) z + logs site (i.1.val+1) i.2 z) :=
  (D.restriction _ _ (Cell.height_lt i.1).le).centre_rate (D.restriction _ _ (Cell.height_lt i.1).le)
    hz ((h _ _).regular (Or.inl hz)) ((h _ _).regular (Or.inl hz))

omit [NeZero d] [NeZero k] in
theorem spectrum.vertical_log (h : D.spectrum T) (i : RowIndex k) (hz : z.re ≠ 0) :
    LogAt (D.verticalPair i) z
      (pairValue (D.row (i.1.val+2) (i.2+1)) (D.row i.1.val (i.2+1)) z z)
      (logs site (i.1.val+2) (i.2+1) z + logs site i.1.val (i.2+1) z) :=
  (D.restriction _ _ (Cell.height_lt i.1)).centre_rate
    (D.restriction _ _ (Nat.le_trans (Nat.le_succ _) (Cell.height_lt i.1).le)) hz
    ((h _ _).regular (Or.inl hz)) ((h _ _).regular (Or.inl hz))

end PhysicalFamily
end Slots
end Kpz.ThermalDefect
