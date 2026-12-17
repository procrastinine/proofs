import Kpz.ThermalPressure.MomentCurvature
import Kpz.ThermalPressure.WeightSystem

/-!
# One smooth coefficient on the hierarchy and all its finite-dimensional restrictions
-/

noncomputable section

open Matrix Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology

namespace Kpz.ThermalPressure

open Kpz.Yangian.Thermodynamic
variable {d n : ℕ} [NeZero d] {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]


open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.Yangian.BoundaryRow Kpz.Experiment Finset
variable {N m L : ℕ} [NeZero m] [NeZero L] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
    (Q : RationalSquare V) (v : Fin N → ℝ) {c : Flows} {t : ℝ}

open Kpz.Yangian.RationalSquare
variable (hc : width c + 1 ≤ m)

open Kpz.Profile Kpz.Profile.Cut Kpz.ThermalState.Fusion
variable {k : ℕ} (site : RowIndex k) {b : ℂ}
    (hv : V.act v ≠ 0) (hb : b * N = k)
    (ha : G.Cadj = 2 * k) (hρ : (ratio k (site.1.val+1) (site.2+1)).re = k * V.cT)

/-- Evaluate the coefficient using the smallest admissible cell.
Increasing the cell does not change this value. -/
def hierarchySpeed (site : RowIndex k) (Q : RationalSquare V) (b : ℂ) (x : Flows) :=
  fullSpeed site Q b (m:=Periodic.width x + 1) le_rfl

include hv

lemma hierarchySpeed_eq (b : ℂ) :
    hierarchySpeed site Q b c = fullSpeed site Q b hc := by
  unfold hierarchySpeed fullSpeed
  rw [weighted_moment Q v _ hv,weighted_moment Q v hc hv]

lemma hierarchySpeed_line (b : ℂ) (X : Line Q m) :
    (fun t => hierarchySpeed site Q b (X.a + t • X.b)) = speed site X b := by
  funext t
  have hi : Periodic.width (X.a + t • X.b) + 1 ≤ m := by
    have h₁ := X.base
    have h₂ := X.direction
    have h := width_line (show Periodic.width X.a ≤ m - 1 by omega)
      (show Periodic.width X.b ≤ m - 1 by omega) t
    omega
  rw [hierarchySpeed_eq Q v hi site hv b]
  exact full_speed_line site X b t hi

open scoped ContDiff in
theorem hierarchySpeed_regular (b : ℂ) :
    ThermalHierarchy.Regular (hierarchySpeed site Q b) := by
  intro U _ _ _ T x
  have hg := Q.moment_regular v T x
  let firstCoeff : U →ₗ[ℝ] ℝ := (Finsupp.lapply 0).comp T
  have hl : ContDiff ℝ ∞ (fun y => x 0 + firstCoeff y) := by
    exact contDiff_const.add firstCoeff.toContinuousLinearMap.contDiff
  have he (y : U) : hierarchySpeed site Q b (x+T y) =
      (ratio k (site.1.val+1) (site.2+1)).re * (x 0 + firstCoeff y) -
      2/(k:ℝ) * ((b*N).re*G.Cadj/4 * ((x 0 + firstCoeff y) * V.cT + G.Cadj/2 *
        (1 / (∑ i, (v i)^2)) * Q.moment v (x+T y))) := by
    rw [hierarchySpeed,fullSpeed,weighted_moment Q v _ hv]
    rfl
  simp_rw [he]
  exact (contDiff_const.mul hl).sub
    (contDiff_const.mul (contDiff_const.mul ((hl.mul contDiff_const).add (contDiff_const.mul hg))))

include hb ha hρ

theorem hierarchySpeed_moment (x : Flows) :
    hierarchySpeed site Q b x = (-(k:ℝ) / ((∑ i, (v i)^2) / k)) * Q.moment v x := by
  rw [hierarchySpeed,speed_moment Q v _ site hv hb ha hρ]
  ring

theorem hierarchySpeed_zero : hierarchySpeed site Q b 0 = 0 := by
  rw [hierarchySpeed_moment Q v site hv hb ha hρ,(Q.statics v hv).zero,mul_zero]

theorem hierarchySpeed_direction (x y : Flows) :
    direction (hierarchySpeed site Q b) x y =
      (-(k:ℝ) / ((∑ i, (v i)^2) / k)) * direction (Q.moment v) x y := by
  simp only [direction,hierarchySpeed_moment Q v site hv hb ha hρ]
  exact deriv_const_mul _ (Q.moment_analytic v x y 0 (Set.mem_univ _)).differentiableAt

end Kpz.ThermalPressure
