import Kpz.ThermalDefect.AnalyticResponse

/-!
# A holomorphic family of gates

All displacement derivatives are ordinary real derivatives at the
entrance. On the real line the logarithmic derivative used here agrees
with the one in the physical train. Away from it we use inverses.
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


def tangent (U : ℂ → Term ι d) (w : ℂ) := Ring.inverse (U w) * deriv U w

def field (U : ℂ → Term ι d) := displaced (tangent U)

def blockGate (m : ℕ) (X : Term ι d) :=
  encodeRegister ι d m (sweep X m)

def entrance (Q : RationalSquare V) (m : ℕ) [NeZero m] (U : ℂ → Term ι d)
    (c : Flows) (w : ℂ) := response Q m (field U w) c

omit [NeZero d] in
lemma real_inside (x : ℝ) : Strip.inside (x:ℂ) := by simp [Strip.inside]

omit [NeZero d] in
lemma block_unit (m : ℕ) (hu : IsUnit X) : IsUnit (blockGate m X) :=
  (sweep_unit hu m).map _

namespace Holomorphic

omit [NeZero d] in
lemma block (h : Holomorphic U) (m : ℕ) : Holomorphic (fun z => blockGate m (U z)) where
  analytic z hz := ((encodeRegister ι d m).toLinearMap.toContinuousLinearMap.analyticAt _).comp
    (analytic_sweep (h.analytic z hz) m)
  unit z hz := block_unit m (h.unit z hz)

omit [NeZero d] in
lemma inv (h : Holomorphic U) (hw : Strip.inside w) :
    AnalyticAt ℂ (fun z => Ring.inverse (U z)) w :=
  analytic_inverse (h.analytic w hw) (h.unit w hw)

omit [NeZero d] in
lemma rate (h : Holomorphic U) (hw : Strip.inside w) :
    AnalyticAt ℂ (tangent U) w := (h.inv hw).mul (h.analytic w hw).deriv

omit [NeZero d] in
lemma jet (h : Holomorphic U) : SpectralJet (field U) :=
  SpectralJet.of_shift fun _ hz => h.rate hz

omit [NeZero d] in
lemma regular (h : Holomorphic U) (Q : RationalSquare V) (m : ℕ) [NeZero m]
    (c : Flows) (hw : Strip.inside w) : AnalyticAt ℂ (entrance Q m U c) w :=
  h.jet.analytic_response Q m c hw

omit [NeZero d] in
lemma agrees (h : Holomorphic U) {x : ℝ}
    (hu : ∀ t, (displaced U x t)ᴴ * displaced U x t = 1) :
    field U x = source (displaced U x) := by
  funext t
  have e := shift_deriv (h.analytic _ (shift_inside (real_inside x) t))
  erw [Displacement.source, e, Matrix.mul_neg, neg_neg, field, displaced, tangent]
  rw [← unit_inverse (hu t)]
  rfl

end Holomorphic

/-- The train and the spectral family need only be specified on a single site. -/
structure ProbeGate (Q : RationalSquare V) (U : ℂ → Term ι d) : Prop
    extends Holomorphic U where
  real : ∀ x : ℝ, ∃ R : Gate ι d, R.R = U x ∧ Intertwines Q R (displaced U x)

namespace ProbeGate

omit [NeZero d] in
lemma real_unit (h : ProbeGate Q U) (x : ℝ) : (U x)ᴴ * U x = 1 := by
  obtain ⟨R,he,_⟩ := h.real x
  rw [← he, R.unit_left]

theorem through (h : ProbeGate Q U) (hc : width c + 1 ≤ m) (hw : Strip.inside w) :
    Through (Q.cellEnergy hc) (blockGate m (U w)) (entrance Q m U c w) := by
  apply Through.continue (h.toHolomorphic.block m)
    (A:=entrance Q m U c) (fun _ hz => h.toHolomorphic.regular Q m c hz) _ hw
  intro x
  obtain ⟨R,he,hi⟩ := h.real x
  rw [entrance,h.toHolomorphic.agrees hi.unitary,← he]
  exact response_real hi hc

end ProbeGate
end Kpz.ThermalDefect
