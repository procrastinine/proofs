import Kpz.ThermalPressure.CutVariance
import Kpz.ThermalPressure.RationalTransport

/-!
# Testing all spin directions with one end variance

The equilibrium observable can be chosen in any nonzero direction.
It identifies the common thermal zero, if one exists, and gives the
transport laws in all directions away from it.
-/

noncomputable section

open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport Kpz.ThermalTransport.Auxiliary Kpz.ThermalDefect
open Kpz.ThermalState Kpz.Rows.Finite Filter Metric
open scoped Matrix.Norms.L2Operator Kronecker MatrixOrder ComplexOrder Topology
open Kpz.Yangian.Thermodynamic
open Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.Profile Kpz.Profile.Cut Kpz.ThermalState.Fusion
open Kpz.ThermalHierarchy Kpz.Profile.Cut.Jet

variable {d N k m : ℕ} [NeZero d] [NeZero m] {G : LieAlg N} {V : Rep G (Fin d)}
    {Q : RationalSquare V} {site i : RowIndex k}
    {α : Type} [Fintype α] [DecidableEq α] {A : Rep G α}
    {J I L : Type} [Fintype J] [Fintype I] [Fintype L]
    {D : ℕ} {b : ℂ}


open Set
namespace Kpz.ThermalPressure
open Kpz.ThermalDefect.Slots


variable (Q : RationalSquare V) (v : Fin N → ℝ) (x : Coeff m) (hv : V.act v ≠ 0)

include hv

theorem variance_monotone (hx : x.val ≠ 0) :
    StrictMono (fun β => β * endVariance Q v x β) := by
  have S := Q.statics v hv
  have hp : 0 < 4/G.Cadj := div_pos (by norm_num) S.casimir
  intro a b hab
  have h := S.potential.overlap_strictAnti S.casimir hx hab
  rw [cut_variance Q v x hv,cut_variance Q v x hv,sub_lt_sub_iff_left,
      mul_assoc,mul_assoc] at h
  exact (mul_lt_mul_iff_right₀ hp).mp h

theorem variance_positive (hx : x.val ≠ 0) (β : ℝ) : 0 < endVariance Q v x β := by
  have S := Q.statics v hv
  rcases lt_trichotomy β 0 with h|h|h
  · have hn := variance_monotone Q v x hv hx h
    simp only [zero_mul] at hn
    exact pos_of_mul_neg_right hn h.le
  · subst β
    have hn := S.potential.overlap_deriv_neg S.casimir hx 0
    rw [cut_slope Q v x hv,neg_mul,neg_lt_zero] at hn
    exact (mul_pos_iff_of_pos_left (div_pos (by norm_num) S.casimir)).mp hn
  · have hn := variance_monotone Q v x hv hx h
    simp only [zero_mul] at hn
    exact (mul_pos_iff_of_pos_left h).mp hn

theorem variance_test (β : ℝ) :
    β ∈ Q.thermalZeros x.val ↔
      β * endVariance Q v x β = G.Cadj / 2 * Q.susceptibility v 0 * x.val 0 := by
  have hp := (Q.statics v hv).casimir.ne'
  rw [Q.mem_thermalZeros v β hv,cut_variance Q v x hv,sub_eq_zero,eq_comm]
  field_simp
  constructor <;> intro h <;> linarith

/-- All directions and all admissible cell lengths have the same test. -/
theorem variance_transport {n : ℕ} [NeZero n] (β : ℝ)
    (ht : β * endVariance Q v x β ≠ G.Cadj / 2 * Q.susceptibility v 0 * x.val 0)
    (w : Fin N → ℝ) (hw : V.act w ≠ 0) (hc : Periodic.width x.val + 1 ≤ n) :
    Laws (Q.physicalCharge hc w β hw).spectrum.symm (Q.physicalCharge hc w β hw).correlation ∧
    RecurrentSpreading (Q.physicalCharge hc w β hw).correlation :=
  Q.hierarchy_spreading hc w β hw (mt (variance_test Q v x hv β).mp ht)

end Kpz.ThermalPressure
