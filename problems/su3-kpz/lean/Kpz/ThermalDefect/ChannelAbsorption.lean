import Kpz.ThermalDefect.Channel
import Kpz.ThermalCurrent.SpinAbsorption
import Kpz.Yangian.RegularNonScalar
import Kpz.ThermalRegister.CellPackets

/-!
# Physical cuts of a spectral row

The order relation rules out scalar scattering. This is enough
to lose the auxiliary input at every real spectral parameter.
The resulting cut is independent of the choice of endpoints.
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

omit [NeZero d] [Nonempty ι] in
lemma gateAt (h : C.Matches P) (u : ℝ) : GateAt A V u (gate P C u).R :=
  P.gate_iff.mpr (raw_ratio h u)

lemma intertwines (Q : RationalSquare V) (h : C.Matches P) (hp : Phases C) (u : ℝ) :
    Intertwines Q (gate P C u) (displaced (spectralGate P C) u) := by
  obtain ⟨R,he,ht⟩ := (probe Q h hp).real u
  have hr : R = gate P C u := by
    cases R
    cases he
    rfl
  exact hr ▸ ht

lemma gate_fresh (h : C.Matches P) (hn : 0 < N) (ha : 0 < A.cT) (hv : 0 < V.cT)
    (u : ℝ) (m : ℕ) [NeZero m] (η : Bond (d^m)) (β : ℝ) :
    Fresh η β (cellGate (gate P C u) m) :=
  Reach.spin_cell_fresh (A := A) (V := V) (gateAt h u).total
    ((gateAt h u).nonscalar (gate P C u).unit_left hn ha hv) m η β

theorem physical_cut (h : C.Matches P) (hp : Phases C)
    (hn : 0 < N) (ha : 0 < A.cT) (hv : 0 < V.cT)
    (hc : width c + 1 ≤ m) (g : GibbsLimit (Q.cellEnergy hc) β)
    (hx : V.act v ≠ 0) (u : ℝ) :
    ∃ X : g.PhysicalCut (cellSpin (V.act v) m),
      ThermalCurrent.Realizes (cellGate (gate P C u) m) (A.act v) X ∧
      ∀ T : Train (Q.cellEnergy hc) (cellGate (gate P C u) m), T.Compresses g X.T := by
  have hf := gate_fresh h hn ha hv u m (Q.cellEnergy hc) β
  have hr : Rotates (gate P C u) A V := (gateAt h u).total
  have hrot := rotate_group (rotates_act hr v) m
  obtain ⟨T,_⟩ := (intertwines Q h hp u).train hc
  have hχ := g.susceptibility_positive _ (cellSpin_trace (V.ntr_act v))
    (cellSpin_ne_zero (V.ntr_act v) hx)
  obtain ⟨X,h₁,h₂,h₃⟩ := hf.physicalCut T g (Q.cell_conservation hc v) hχ hrot
  exact ⟨X,⟨h₁,h₂,h₃⟩,fun U => U.compresses hf.buffered (X.row h₂)⟩

end Channel
end Kpz.ThermalDefect
