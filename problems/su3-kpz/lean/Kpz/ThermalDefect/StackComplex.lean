import Kpz.ThermalDefect.PathGate

/-!
# Multiplication before the thermal limit

We can check the train on the real axis, including its action on a
fixed complex insertion. Continuation in the second rapidity gives
the incoming perturbation of a pair even on the edge of the strip.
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


omit [DecidableEq ι] in
lemma SpectralJet.add {A B : ℂ → ℝ → Mat ι} (h : SpectralJet A) (g : SpectralJet B) :
    SpectralJet (fun w t => A w t + B w t) where
  smooth v hv := (h.smooth v hv).add (g.smooth v hv)
  local_smooth v hv := by
    filter_upwards [h.local_smooth v hv,g.local_smooth v hv] with z h1 h2
    filter_upwards [h1,h2] with t ht ht'
    exact ht.add ht'
  analytic v hv n := by
    refine ((h.analytic v hv n).add (g.analytic v hv n)).congr ?_
    filter_upwards [h.local_smooth v hv,g.local_smooth v hv] with z h1 h2
    have hle : (n:ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    exact (iteratedDeriv_fun_add (h1.self_of_nhds.of_le hle)
      (h2.self_of_nhds.of_le hle)).symm

omit [NeZero d] in
lemma perturbed_jet (h : Holomorphic D) (hf : Smooth F) :
    SpectralJet (fun v t => incoming (F t) (displaced D v t) (field D v t)) := by
  have hi : SpectralJet (displaced (fun z => Ring.inverse (D z))) :=
    SpectralJet.of_shift fun _ hz => h.inv hz
  exact (h.jet.map (gB ι).toLinearMap).add
    (((hi.map (gB ι).toLinearMap).mul ((SpectralJet.fixed hf).map (gA κ).toLinearMap)).mul
      ((SpectralJet.of_shift h.analytic).map (gB ι).toLinearMap))

omit [NeZero d] in
lemma analytic_incoming {U' : ℂ → Term κ d} (X : Term ι d) (h : Holomorphic D)
    (ha : AnalyticAt ℂ (fun z => U' z) w) (hw : Strip.inside w) :
    AnalyticAt ℂ (fun z => incoming X (D z) (U' z)) w := by
  let L := (gB ι (d:=d) (β:=κ)).toLinearMap.toContinuousLinearMap
  exact ((L.analyticAt _).comp ha).add
    ((((L.analyticAt _).comp (h.inv hw)).mul analyticAt_const).mul
      ((L.analyticAt _).comp (h.analytic w hw)))

theorem ProbeGate.complex_product (h : ProbeGate Q D) (hf : Smooth F)
    (hc : width c ≤ m) (hw : Strip.inside w) :
    response Q m (fun t => incoming (F t) (displaced D w t) (field D w t)) c =
    incoming (response Q m F c) (blockGate m (D w)) (entrance Q m D c w) := by
  apply along_strip
    (f:=fun z => response Q m (fun t => incoming (F t) (displaced D z t) (field D z t)) c)
    (g:=fun z => incoming (response Q m F c) (blockGate m (D z)) (entrance Q m D c z))
    (fun _ hz => (perturbed_jet h.toHolomorphic hf).analytic_response Q m c hz)
    (fun _ hz => analytic_incoming _ (h.toHolomorphic.block m)
      (h.toHolomorphic.regular Q m c hz) hz) _ hw
  intro x
  obtain ⟨R,he,hk⟩ := h.real x
  rw [← he]
  exact response_stack hk hf (h.toHolomorphic.jet.smooth _ (real_inside x)) hc

def pairField (U : ℂ → Term ι d) (D : ℂ → Term κ d) (z w : ℂ) (t : ℝ) :=
  incoming (field U z t) (displaced D w t) (field D w t)

omit [NeZero d] in
lemma pair_smooth (hu : Holomorphic U) (hd : Holomorphic D)
    {z : ℂ} (hz : Strip.inside z) (hw : Strip.inside w) : Smooth (pairField U D z w) :=
  (perturbed_jet hd (hu.jet.smooth z hz)).smooth w hw

theorem ProbeGate.stack (hu : Holomorphic U) (hd : ProbeGate Q D)
    (hc : width c ≤ m) {z : ℂ} (hz : Strip.inside z) (hw : Strip.inside w) :
    response Q m (pairField U D z w) c =
    incoming (entrance Q m U c z) (blockGate m (D w)) (entrance Q m D c w) :=
  hd.complex_product (hu.jet.smooth z hz) hc hw

end Kpz.ThermalDefect
