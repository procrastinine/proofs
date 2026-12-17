import Kpz.ThermalDefect.RectangularCurvature

/-!
# The exceptional inverse temperature for a rectangular site

The time factor has at most one zero. When exchange is added to
a flat direction, the first-order shift of that zero depends only on
the end variance at the trace.
-/
noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.Profile Kpz.Profile.Scatter
open Kpz.Profile.Scatter.Sectors Kpz.ThermalState.Fusion
open Kpz.ThermalPressure Kpz.Profile.Cut Kpz.CurrentBound

namespace Kpz.ThermalDefect.Slots.Rectangular

variable {n d p a s b m : ℕ} [NeZero d] [NeZero p] {S : Kpz.LaxFamily.Setting n d}
  (B : RectangleModule (Fin p) d b m) (hS : IsDefiningSU S) (hb : b ≤ d)
open Kpz.ThermalPressure Kpz.ThermalHierarchy Kpz.Profile.Scatter.Cell
open Kpz.Profile.Scatter.RectangleModule

variable {site : RowIndex d}
  (D : RectangleModule (Fin p) d (site.1.val+1) (site.2+1))
  (F : PhysicalFamily (square D hS (rank_bound site)) site)
open Kpz.ThermalState Kpz.ThermalPressure Kpz.Yangian.Cells
open Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.Yangian.Thermodynamic
variable {r : ℕ} [NeZero r]

open Filter Topology

theorem temperature {x : Coeff r} (hx : x ≠ 0) :
    AnalyticOnNhd ℝ (timeFactor site (chain hS D) (factor d) x) Set.univ ∧
    (∀ β, deriv (timeFactor site (chain hS D) (factor d) x) β < 0) ∧
    (x.val 0 = 0 → ∀ β, timeFactor site (chain hS D) (factor d) x β = 0 ↔ β = 0) ∧
    (∀ β, timeFactor site (chain hS D) (factor d) x β = 0 →
      (∀ t, timeFactor site (chain hS D) (factor d) x t = 0 ↔ t = β) ∧
      (0 < β ↔ 0 < x.val 0) ∧ (β < 0 ↔ x.val 0 < 0)) := by
  obtain ⟨F,hc⟩ := physical_family hS D
  exact rectangular_temperature (charts hS D F hc) (probe_swap hS D F)
    (probe_trace hS D F) hx

include hS in
lemma normal : ∃ v : Fin n → ℝ, v ≠ 0 ∧ ∑ i, (v i)^2 = (d:ℝ) := by
  let i₀ : Fin n := ⟨0,spin_count hS⟩
  let v : Fin n → ℝ := Pi.single i₀ (Real.sqrt d)
  have hd : 0 < (d:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  refine ⟨v,?_,?_⟩
  · intro hz
    have h : v i₀ ≠ 0 := by simpa [v] using (Real.sqrt_pos.2 hd).ne'
    exact h (congrFun hz i₀)
  · simp [v,Pi.single_apply,ite_pow,Real.sq_sqrt hd.le]

def unitVariance (c : Coeff r) :=
  deriv (deriv (endValue (affine (chain hS D) 0 c) (factor d))) 0

theorem weak_crossing (e c : Coeff r) (he : e.val 0 = 1) (hc : c.val 0 = 0)
    (hn : c ≠ 0) :
    0 < unitVariance hS D c ∧
    WeakCrossing (chain hS D) site (factor d) e c
      (d * (ratio d (site.1.val+1) (site.2+1)).re / unitVariance hS D c) := by
  obtain ⟨v,hv,hL⟩ := normal hS
  have hu := (spin hS D).act_ne_zero (spin_positive hS D) v hv
  unfold unitVariance
  rw [origin hS D v hv,hL,div_self (show (d:ℝ) ≠ 0 by exact_mod_cast NeZero.ne d),div_one]
  exact weak_exchange (Q:=chain hS D) (site:=site) v hu hL (factor_rank hS)
    (adjoint hS) (spin_ratio hS D) e c he hc hn

theorem current_transition (hr : 4 ≤ r) {q : One d} (hq : q.IsHermitian)
    (ht : Matrix.trace q = 0) (hn : q ≠ 0) :
    WeakCrossing (chain hS D) site (factor d) (basisCharge r 0 (by omega))
      (basisCharge r 1 hr)
      (d * (ratio d (site.1.val+1) (site.2+1)).re / unitCurrent hS D q) := by
  rw [← (current_curvature hS D hr hq ht hn).2.1]
  refine (weak_crossing hS D _ _ ?_ ?_ ?_).2
  · simp [basisCharge,ThermalHierarchy.axis]
  · simp [basisCharge,ThermalHierarchy.axis]
  · intro hz
    have he : (basisCharge r 1 hr).val 1 = 1 := by simp [basisCharge,ThermalHierarchy.axis]
    rw [hz] at he
    exact zero_ne_one he

end Kpz.ThermalDefect.Slots.Rectangular
