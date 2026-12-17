import Kpz.YangianBoundary.WindowEnd
import Kpz.YangianBoundary.OrderedThreshold

/-!
# Ordinary overlap on physical windows of every radius

The interval from −R to R has R+1 sites to the left of the cut
and R to the right. Its endpoints do not need to coincide with cell
boundaries. The current and all spins belong to the same Gibbs state.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.RationalSquare

open Kpz.Setting Cells Periodic

variable {N d m n : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    (Q : RationalSquare V) {c : Flows} (hc : width c + 1 ≤ m) (v : Fin N → ℝ) (β : ℝ)

/-- The expectation of the current times the ordered charge, without
imaginary-time averaging. The cell containing site zero is the last
cell to the left of the cut. -/
def windowOverlap (R : ℕ) : ℂ :=
  let n := R/m
  bulkValue (Q.cellEnergy hc) β
    (chainJ (Q.cellEnergy hc) (cellSpin (V.act v) m) n *
      cellMap d m (edges n+1)
        (padL d 0 (m*(edges n+1)) (cutOrigin m R) (2*R+1)
          (ordered V (V.act v) (2*R+1))))

theorem microscopic_overlap :
    Tendsto (Q.windowOverlap hc v β) atTop
      (𝓝 (ThermalHierarchy.overlap (Q.moment v) G.Cadj c β : ℂ)) := by
  have h : Tendsto (fun R : ℕ => R/m) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop (b*m)] with R hR
    exact (Nat.le_div_iff_mul_le (NeZero.pos m)).mpr hR
  obtain ⟨A,r,hA,hr,hr',he⟩ := Q.missing_bound hc v β
  let Y (R : ℕ) := bulkValue (Q.cellEnergy hc) β (Q.orderedProduct hc v (R/m))
  have hY : Tendsto Y atTop (𝓝 (ThermalHierarchy.overlap (Q.moment v) G.Cadj c β : ℂ)) :=
    (Q.ordered_overlap hc v β).comp h
  have hD : Tendsto (fun R => Y R - Q.windowOverlap hc v β R) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun R => ?_)
      ((boxCost_tendsto_zero 2 hA hr.le hr').comp h)
    rw [windowOverlap,ordered_interval V _ (cut_fits R)]
    exact he _ _ (middle_covered R)
  simpa only [sub_sub_cancel,sub_zero] using hY.sub hD

theorem microscopic_zero :
    Tendsto (Q.windowOverlap hc v β) atTop (𝓝 0) ↔
      ThermalHierarchy.overlap (Q.moment v) G.Cadj c β = 0 := by
  constructor
  · intro h
    exact Complex.ofReal_eq_zero.mp (tendsto_nhds_unique (Q.microscopic_overlap hc v β) h)
  intro h
  simpa only [h,Complex.ofReal_zero] using Q.microscopic_overlap hc v β

variable (hv : V.act v ≠ 0)
include hv

theorem microscopic_law :
    Tendsto (Q.windowOverlap hc v β) atTop
      (𝓝 ((if β = 0 then 2 * Q.susceptibility v 0 * c 0
        else -G.Cadj * Q.moment v (β • c) / β : ℝ) : ℂ)) := by
  have S := Q.statics v hv
  have he := Q.microscopic_overlap hc v β
  split_ifs with hβ
  · subst β
    rwa [S.trace_overlap] at he
  rwa [S.potential.overlap_eq _ _ hβ] at he

theorem microscopic_cancellation (hne : c ≠ 0)
    (hz : Tendsto (Q.windowOverlap hc v β) atTop (𝓝 0)) :
    deriv (ThermalHierarchy.overlap (Q.moment v) G.Cadj c) β < 0 ∧
      (∀ t, Tendsto (Q.windowOverlap hc v t) atTop (𝓝 0) ↔ t = β) ∧
      (0 < β ↔ 0 < c 0) ∧ (β < 0 ↔ c 0 < 0) := by
  obtain ⟨hd,hu,h⟩ := (Q.statics v hv).cancellation hne ((Q.microscopic_zero hc v β).mp hz)
  exact ⟨hd,fun t => (Q.microscopic_zero hc v t).trans (hu t),h⟩

theorem microscopic_threshold (hne : c ≠ 0) {h : ℝ} (hh : 0 < h)
    (hw : width (h • axis 0 + shift c) + 1 ≤ m) :
    (∃ β : ℝ, 0 < β ∧ Tendsto (Q.windowOverlap hw v β) atTop (𝓝 0)) ↔
      h < threshold (Q.susceptibility v) (Q.drift v c) := by
  simp only [Q.microscopic_zero]
  exact Q.threshold_iff v hv hne hh

end Kpz.Yangian.RationalSquare
