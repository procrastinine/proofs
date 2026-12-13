import Kpz.Headline.TraceFamily
import Kpz.Profile.WaveSquareRealization

/-!
# The physical square supplies the finite-colour comparison
-/

noncomputable section

open Set Filter Real Matrix
open scoped Topology

namespace Kpz.Headline

open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate
open Kpz.Profile.Schur.ComplexKernel
open Angular.RankOne

theorem Static.Family.available (B : Static.Family) {n : ℕ} [NeZero n] (h : Large n) :
    Available (B.D n) n := by
  have hd := Static.Family.dimension h
  let : NeZero (n-1) := ⟨by omega⟩
  have m := B.model n hd
  obtain ⟨_,hh,ht⟩ := Kpz.Profile.Cut.normalize_probe m.hermitian m.traceless
  intro u x hu
  exact m.source.classical.available hd m.source.regular hh ht m.moment m.source.origin
    m.stationary m.measurable m.scale m.cost hu

theorem Static.Family.squares (B : Static.Family) :
    Square B.D measurement :=
  Square.of_available B.available

end Kpz.Headline
