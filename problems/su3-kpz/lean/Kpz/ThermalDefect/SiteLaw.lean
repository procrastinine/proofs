import Kpz.ThermalDefect.Means
import Kpz.ThermalDefect.JetTrace

/-!
# A single-site fusion test for a physical hierarchy

The data consist of matrices on one site, independent of the size of
a cell, the orders of the charges, and the real couplings. The conclusion
concerns the limiting centred partition ratios along an arbitrary line
of finite flows.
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

variable {J : Type} {L : Line Q m} {P : J → SpectralRow Q}
    {M W T : Beam d} {s r : Finset J} {u : ℝ}

open Kpz.Profile Kpz.ThermalState.Fusion

omit [NeZero d] in
lemma SpectralRow.analytic_map {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (R : SpectralRow Q) (m : ℕ) [NeZero m] (c : Flows) {w : ℂ} (hw : Strip.inside w)
    (L : Term R.Aux (d^m) →ₗ[ℂ] E) :
    AnalyticAt ℂ (fun v => L (entrance Q m R.U c v)) w :=
  (L.toContinuousLinearMap.analyticAt _).comp (R.gate.toHolomorphic.regular Q m c hw)

section
open scoped Matrix.Norms.L2Operator

omit [NeZero d] in
lemma SpectralRow.regular (R : SpectralRow Q) (L : Line Q m) {w : ℂ} (hw : Strip.inside w) :
    AnalyticAt ℂ (R.curve L).A w ∧ AnalyticAt ℂ (R.curve L).B w :=
  ⟨R.analytic_map m L.a hw (LinearMap.id : Term R.Aux (d^m) →ₗ[ℂ] _),
    R.analytic_map m L.b hw (LinearMap.id : Term R.Aux (d^m) →ₗ[ℂ] _)⟩

end

def SpectralRow.pair (R : SpectralRow Q) (z w : ℂ)
    (hz : Strip.inside z) (hw : Strip.inside w) :=
  (R.atPoint z hz).follow R w hw

def RealPair (R : SpectralRow Q) (z w : ℂ) : Prop :=
  ∃ (hz : Strip.inside z) (hw : Strip.inside w) (M : Beam d),
    Skew M.F ∧ Nonempty (Beam.Change M (R.pair z w hz hw))

theorem RealPair.cell {R : SpectralRow Q} {z w : ℂ} (h : RealPair R z w)
    (L : Line Q m) (t : ℝ) :
    hermitianPair (L.bond t) ((R.curve L).row t z) ((R.curve L).row t w) := by
  obtain ⟨hz,hw,M,hs,⟨he⟩⟩ := h
  exact ⟨M.row L t, ⟨Beam.combine (R.atPoint z hz) R w hw he L t⟩,
    L.transfer_skew M.smooth hs t⟩

variable {k : ℕ} {rows : RowIndex k → SpectralRow Q} {G0 : Family k}
  {i : RowIndex k}

def SpectralRow.edge (R : SpectralRow Q) (u : ℝ) :=
  R.pair _ _ (inside_top u) (inside_bottom u)

def Splits (rows : RowIndex k → SpectralRow Q) (G0 : Family k) (i : RowIndex k) (u : ℝ) : Prop :=
  ∃ M W : Beam d, Factors rows u (Fusion.H i) M ∧ Factors rows u (Fusion.V i) W ∧
    Beam.TraceDecomposition ((rows i).edge u) W M (base i) ∧
    IsSource M W u (G0 i)

theorem Splits.cell (h : Splits rows G0 i u) (L : Line Q m) (t : ℝ) :
    diagram (L.bond t) (fun j => ((rows j).curve L).row t u) (Fusion.H i) (Fusion.V i)
      (((rows i).curve L).row t ((u:ℂ)+Complex.I/2))
      (((rows i).curve L).row t ((u:ℂ)-Complex.I/2))
      (base i) (Fusion.source G0 (L.interaction t) i u) := by
  obtain ⟨M,W,hm,hw,he,hs⟩ := h
  let R := rows i
  exact ⟨(R.edge u).row L t,M.row L t,W.row L t,
    ⟨Beam.combine (R.atPoint _ (inside_top u)) R _ (inside_bottom u)
      (Beam.Change.refl (R.edge u)) L t⟩,hm.cell L t,hw.cell L t,he.cell L t,hs.cell L t⟩

structure SiteLaw (rows : RowIndex k → SpectralRow Q) (G0 : Family k) : Prop where
  conjugate : ∀ i (u y : ℝ), 0 < y → y < 1/2 →
    RealPair (rows i) ((u:ℂ)+y*Complex.I) ((u:ℂ)-y*Complex.I)
  fusion : ∀ i u, Splits rows G0 i u

namespace SiteLaw

variable (h : SiteLaw rows G0)
include h

theorem rectangles (L : Line Q m) :
    Rectangles (Q.cellEnergy L.base) (Q.cellEnergy L.direction)
      (fun i => (rows i).curve L) (fun t => Fusion.source G0 (L.interaction t)) where
  regular i _ hz := (rows i).regular L hz
  real t i u := (rows i).herm L t u
  pair t i u y hy hy' := (h.conjugate i u y hy hy').cell L t
  edge t i u := (h.fusion i u).cell L t

end SiteLaw

def ratios (L : Line Q m) (rows : RowIndex k → SpectralRow Q) :=
  family (Q.cellEnergy L.base) (Q.cellEnergy L.direction) (fun i => (rows i).curve L)

theorem SiteLaw.equation (h : SiteLaw rows G0) (L : Line Q m) (t : ℝ) :
    Equation (ratios L rows t) (Fusion.source G0 (L.interaction t)) :=
  (h.rectangles L).equation t

theorem SiteLaw.regular (h : SiteLaw rows G0) (L : Line Q m) :
    Regular (ratios L rows) := (h.rectangles L).regular_family

end Kpz.ThermalDefect
