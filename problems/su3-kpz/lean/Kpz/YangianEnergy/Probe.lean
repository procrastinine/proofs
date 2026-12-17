import Kpz.YangianEnergy.SawCurrent
import Kpz.YangianEnergy.CellSupport
import Kpz.YangianEnergy.DriftLimit

/-!
# Spin and current insertions in a common Gibbs state

A field derivative can be applied to either the spin or the current
of another flow. The boost transforms the spin into the exchange
current and each current into the current of the successor flow.
Here the current being tested can differ from the flow in the Gibbs
weight.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast

namespace Kpz.Yangian

open Kpz.ThermalState Kpz.ThermalHierarchy

open Periodic Cells

inductive Probe where
  | spin
  | current (c : Flows)

def Probe.successor : Probe → Flows
  | .spin => axis 0
  | .current c => shift c

def Probe.width : Probe → ℕ
  | .spin => 1
  | .current c => Periodic.width c + 1

variable {N d L m : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    [NeZero d] [NeZero L] [NeZero m]

namespace RationalSquare

variable (Q : RationalSquare V) (v : Fin N → ℝ) (p : Probe)

def read (p : Probe) (j : Fin L) : ChainOp d L :=
  match p with
  | .spin => loc j (V.act v)
  | .current c => Q.currentAt c v j

def extensive (L : ℕ) [NeZero L] (p : Probe) : ChainOp d L :=
  ∑ j, Q.read v p j

theorem read_around (j : Fin L) : Periodic.Around j p.width (Q.read v p j) := by
  cases p with
  | spin =>
    intro k hk X
    exact loc_comm hk.ne X _
  | current c => exact (Q.currentAt_around c v j).enlarge (Nat.le_succ _)

def probeTerm (p : Probe) (hp : p.width ≤ m) : LocalTerm d m :=
  match p with
  | .spin => spinTerm (V.act v) (V.act_herm v) m
  | .current c => Q.currentTerm (c := c) hp v

theorem probe_grouped (hp : p.width ≤ m) (hL : 4 ≤ L) :
    reindex (pack d m L) (pack d m L) (Q.extensive v (m*L) p) =
      hamiltonian hL (Q.probeTerm v p hp).bond := by
  cases p with
  | spin => exact (spinTerm (V.act v) (V.act_herm v) m).grouped hL
  | current c => exact Q.current_grouped hp v hL

theorem current_exchange (hL : 4 ≤ L) (j : Fin L) :
    Q.currentAt (axis 0) v j = outgoing hL Q.h8 (V.act v) j := by
  have he (i : Fin L) : Q.flowDensity i (axis 0) = link hL Q.h8 i := by
    simp only [flowDensity, axis, Finsupp.linearCombination_single, one_smul]
    exact Q.densityAt_zero i (next_ne hL i).symm
  rw [currentAt, funext he, cut_bond hL (Q.invariant.act v)]

omit [NeZero m] in
theorem saw_read (hL : 4 ≤ L) (hm : p.width ≤ m) (hj : 4*m+8 < L)
    (j : Fin L) (ha : Apart (4*m+8) j 0) :
    ∃ i : Fin L, spinDeriv (saw hL Q.h8 j) (Q.read v p j) =
      -Q.read v (.current p.successor) i := by
  cases p with
  | spin =>
    refine ⟨j-1, ?_⟩
    change Complex.I • adM _ (loc j (V.act v)) = -Q.currentAt (axis 0) v (j-1)
    rw [Q.current_exchange v hL, saw_site hL (Q.invariant.act v) j ha.ne]
  | current c =>
    change Periodic.width c + 1 ≤ m at hm
    exact ⟨j,Q.saw_current hL (by omega : Periodic.width c + 1 ≤ L) v j (ha.mono (by omega))⟩

end RationalSquare
end Kpz.Yangian
