import Kpz.Profile.WaveExchangeCut
import Kpz.Profile.WaveContactBounds
import Kpz.Profile.WaveSmearPhysical

/-!
# A uniform radius for the physical phase estimate
-/

noncomputable section

open Filter Topology Matrix MeasureTheory ProbabilityTheory Kpz.Lax Kpz.CurrentBound
  Kpz.Rows Kpz.Rows.Gate Kpz.Setting Kpz.Fibre Kpz.Transport Kpz.ZeroMomentum
open scoped InnerProductSpace ComplexConjugate ProbabilityTheory ENNReal

namespace Kpz.Profile.Cut.JointRows.Continuation

open Real Set

variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}
  {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel ℝ Ω}

open Kpz.LaxFamily Scatter Scatter.RectangleModule

variable {n : ℕ} {S : Kpz.LaxFamily.Setting n d} {hS : IsDefiningSU S}
  {Q : Matrix (Fin d) (Fin d) ℂ}

variable {J : JointRows hS q Q κ} (A : J.Continuation)

variable [IsMarkovKernel κ]

open Angle


include A in
theorem physical_difference (hJ : J.Physical) (hq : trace q = 0)
    {i : RowIndex d} (hs : d ≤ i.2+1) :
    LocalDifference Q i (Chain.radius d (i.2+1)) := by
  intro u x y hx hxy hy hδ
  have hx' : |x| < 1 := by rw [abs_of_nonneg hx]; exact hxy.trans hy
  have hy' : |y| < 1 := by rw [abs_of_nonneg (hx.trans hxy.le)]; exact hy
  let R := exteriorRectangle (row_height i) (i.2+1)
  have h := R.pairDistance_window (Nat.succ_pos _) (row_height_lt i) S.two_le hs
    u J.hermitian J.traceless J.normalized_square hx hxy hy hδ
  rw [cutDifference,A.mixed_distance hJ hq i u u hx' hy']
  rw [Nat.cast_succ] at h
  exact h


end Kpz.Profile.Cut.JointRows.Continuation
