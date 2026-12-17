import Kpz.ThermalRegister.FiniteUpper
import Kpz.ThermalRegister.CellPackets
import Kpz.ThermalRegister.QuadraticSite
import Kpz.ThermalCurrent.VertexLaurentPhysical
import Kpz.ThermalFlow.HierarchyUpper

/-!
# Every fixed flow with a quadratic auxiliary ladder

The spectral upper estimate needs one slope at each target exponent.
The finite-wave estimate can meet any eventual condition on that slope,
so it can be applied with the bound on the spin carried through a cut.
The lower response uses an independent choice of slope.
-/

noncomputable section

open Matrix Finset Filter Kpz.Lax Kpz.Rows Kpz.Setting Kpz.CurrentBound
open Kpz.LaxFamily Kpz.Yangian Kpz.Yangian.Cells Kpz.ThermalTransport
open Kpz.ThermalHierarchy Kpz.ThermalRegister.Response
open scoped Topology Matrix.Norms.L2Operator

namespace Kpz.ThermalCurrent

open ShortRoot Quadratic

variable {N d m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N}
    {V : Rep G (Fin d)} {c : Flows} {h β : ℝ} {v : Fin N → ℝ}

/-- The operator estimate is tested at only one polynomial wave length.
Its constant is independent of momentum. -/
theorem QuadraticSite.finite_waves (hs : QuadraticSite V) (Q : RationalSquare V)
    (hc : Periodic.width c + 1 ≤ m) (g : GibbsLimit (Q.cellEnergy hc) β)
    (hx : V.act v ≠ 0) {a M : ℕ} (ha : 1 ≤ a) (hM : 1 ≤ M) :
    g.FiniteWaves (cellSpin (V.act v) m) (g.averagedCurrent (cellSpin (V.act v) m)) a M := by
  obtain ⟨_,⟨T⟩⟩ := hs
  have hy : v ≠ 0 := by
    intro he
    apply hx
    simp [he,Rep.act]
  obtain ⟨i,_⟩ := Function.ne_iff.mp hy
  obtain ⟨u,⟨C,hC,R,hb,hr⟩,D,hD,hw⟩ :=
    Laurent.Network.wave_bound T Q i.pos hc g v ha hM
      (Cell.ladder_cuts Q hc g T T.positive hx)
  refine ⟨C,D,zero_le_one.trans hC,hD.le,R,hb,?_⟩
  have he := hw (GibbsLimit.PhysicalCut.operator R) (Eventually.of_forall hr)
  filter_upwards [he (WaveScales.duration a M + 1)] with r h k
  exact h k _ le_rfl

theorem QuadraticSite.spin_upper (hs : QuadraticSite V) (Q : RationalSquare V)
    (hc : Periodic.width c + 1 ≤ m) (g : GibbsLimit (Q.cellEnergy hc) β)
    (hx : V.act v ≠ 0) :
    g.SpinUpper (cellSpin (V.act v) m) :=
  GibbsLimit.averaged_spinUpper fun _ ha => hs.finite_waves Q hc g hx ha ha

theorem QuadraticSite.hierarchy_upper (hs : QuadraticSite V) (Q : RationalSquare V) :
    Q.HierarchyUpper :=
  fun hc _ hx _ => hs.spin_upper Q hc _ hx

end Kpz.ThermalCurrent
