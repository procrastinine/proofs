import Kpz.ThermalDefect.ChannelAbsorption
import Kpz.ThermalDefect.CellInterchange
import Kpz.ThermalDefect.RealPair

/-!
# Thermal overlaps from pair spectra

The invariant channels determine both physical cuts. A third
spectrum on the two auxiliary spins supplies their exchange.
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

variable {U : ℂ → Term ι d} {D : ℂ → Term κ d} {w : ℂ}

open Kpz.ThermalState.Fusion
variable {I J : Type*} [Fintype I] [Fintype J] {A : LaxFamily.Rep G ι}
    {P : PairSpectrum A V J} {C : Coordinates J I}


namespace Channel
open Kpz.ThermalVertex
open scoped InnerProductSpace
variable [Nonempty ι] {β : ℝ} {v : Fin N → ℝ}

open Laurent

variable [Nonempty κ] {I' J' K L : Type*} [Fintype I'] [Fintype J'] [Fintype K] [Fintype L]
    {B : LaxFamily.Rep G κ} {P' : PairSpectrum B V J'} {C' : Coordinates J' I'}
    {E : PairSpectrum A B K} {D : Coordinates K L}

lemma swaps (h : C.Matches P) (hp : Phases C)
    (h' : C'.Matches P') (hp' : Phases C') (e : D.Matches E) (ep : Phases D)
    (x y : ℝ) (m : ℕ) :
    Swaps (E.op (D.raw (x-y))) (cellGate (gate P C x) m).R (cellGate (gate P' C' y) m).R := by
  have he := E.yang_baxter P P' (raw_continuous ep) (raw_continuous hp) (raw_continuous hp')
    (raw_ratio e) (raw_ratio h) (raw_ratio h') x y 0
  rw [sub_zero,sub_zero] at he
  exact Swaps.cell (R := gate P C x) (S := gate P' C' y) (swaps_of_legs he) m

theorem pair (h : C.Matches P) (hp : Phases C)
    (h' : C'.Matches P') (hp' : Phases C') (e : D.Matches E) (ep : Phases D)
    (hn : 0 < N) (ha : 0 < A.cT) (hb : 0 < B.cT) (hv : 0 < V.cT)
    (hc : width c + 1 ≤ m) (g : GibbsLimit (Q.cellEnergy hc) β)
    {w : Fin N → ℝ} (hv₀ : V.act v ≠ 0) (hw₀ : V.act w ≠ 0)
    (x y : ℝ) {X : g.PhysicalCut (cellSpin (V.act v) m)}
    {Y : g.PhysicalCut (cellSpin (V.act w) m)}
    (hx : Realizes (cellGate (gate P C x) m) (A.act v) X)
    (hy : Realizes (cellGate (gate P' C' y) m) (B.act w) Y)
    (T : Train (Q.cellEnergy hc) (joinGate (cellGate (gate P C x) m)
      (cellGate (gate P' C' y) m))) :
    Tendsto (fun k => gibbs (T.centre k) β (Train.register (d^m)
      (turnBy (E.op (D.raw (x-y)))ᴴ (auxHom ι κ (A.act v)) * siteHom ι κ (B.act w)) k))
      atTop (𝓝 ⟪X.transported,Y.transported⟫_ℂ) := by
  have hs := ConservedRotations.cell (B := B.T) (R := gate P' C' y)
    (Q.conserves_cell hc) (gateAt h' y).total
  exact GibbsLimit.PhysicalCut.pair T (swaps h hp h' hp' e ep x y m)
    (E.op_unitary (unit D (x-y))).1 (A.act_herm v)
    (gate_fresh h hn ha hv x m _ β) (gate_fresh h' hn hb hv y m _ β)
    (g.susceptibility_positive _ (cellSpin_trace (V.ntr_act v))
      (cellSpin_ne_zero (V.ntr_act v) hv₀))
    (g.susceptibility_positive _ (cellSpin_trace (V.ntr_act w))
      (cellSpin_ne_zero (V.ntr_act w) hw₀))
    hx hy hs (CommutatorDirection.of_act B w)

end Channel
end Kpz.ThermalDefect
