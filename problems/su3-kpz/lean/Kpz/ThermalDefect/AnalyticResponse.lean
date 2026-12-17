import Kpz.ThermalDefect.SpectralJet

/-!
# Holomorphy of the perturbation produced by a finite flow

A physical walk enters on each side of the insertion. Its derivatives
are only taken in the real displacement, so no holomorphic dependence
of the walk on a complex displacement is needed.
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

open Kpz.Profile.Cut.Jet Fin.NatCast


namespace SpectralJet

variable {U W : ℂ → ℝ → Mat ι}

omit [DecidableEq ι] [DecidableEq κ] in
lemma map (h : SpectralJet U) (L : Mat ι →ₗ[ℂ] Mat κ) :
    SpectralJet (fun w t => L (U w t)) where
  smooth w hw := smooth_linear (L.restrictScalars ℝ) (h.smooth w hw)
  local_smooth w hw := by
    filter_upwards [h.local_smooth w hw] with v hv
    filter_upwards [hv] with t ht
    exact (L.toContinuousLinearMap.restrictScalars ℝ).contDiff.contDiffAt.comp t ht
  analytic w hw n := by
    refine ((L.toContinuousLinearMap.analyticAt _).comp (h.analytic w hw n)).congr ?_
    filter_upwards [h.local_smooth w hw] with v hv
    exact (jet_map_local (L.toContinuousLinearMap.restrictScalars ℝ) hv n).symm

lemma mul (h : SpectralJet U) (g : SpectralJet W) :
    SpectralJet (fun w t => U w t * W w t) where
  smooth w hw := (h.smooth w hw).mul (g.smooth w hw)
  local_smooth w hw := by
    filter_upwards [h.local_smooth w hw, g.local_smooth w hw] with v hu hv
    filter_upwards [hu, hv] with t ht ht'
    exact ht.mul ht'
  analytic w hw n := by
    have ha : AnalyticAt ℂ (fun v => ∑ i ∈ range (n+1),
        (n.choose i : Mat ι) * iteratedDeriv i (U v) 0 * iteratedDeriv (n-i) (W v) 0) w := by
      apply Finset.analyticAt_fun_sum
      exact fun i _ => (analyticAt_const.mul (h.analytic w hw i)).mul (g.analytic w hw (n-i))
    refine ha.congr ?_
    filter_upwards [h.local_smooth w hw, g.local_smooth w hw] with v hu hv
    have hle : (n:ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    exact (iteratedDeriv_fun_mul (hu.self_of_nhds.of_le hle)
      (hv.self_of_nhds.of_le hle)).symm

end SpectralJet
variable {X : ℂ → ℝ → Term ι d}
namespace SpectralJet

omit [NeZero d] in
lemma moved (h : SpectralJet X) (Q : RationalSquare V) (m : ℕ) [NeZero m]
    (n : ℕ) : SpectralJet (fun w => Probe.moved Q (0:Fin m) n (X w)) := by
  have hp := smooth_linear ((eB2 ι).toLinearMap.restrictScalars ℝ)
    (walk_smooth Q (0:Fin m) n)
  exact ((fixed hp).mul (h.map (auxHom _ _).toLinearMap)).mul (fixed (smooth_star hp))

omit [NeZero d] in
lemma endpoint (h : SpectralJet X) (Q : RationalSquare V) (m : ℕ) [NeZero m] :
    SpectralJet (fun w => Probe.endpoint Q m (X w)) := by
  let j := (0:Fin m) + ((m-1 : ℕ):Fin m)
  let P := eB2 ι (exchangeAt (d:=d) j)
  have hp : Smooth (fun _ => P) := contDiff_const
  have he := ((fixed hp).mul (h.moved Q m (m-1))).mul (fixed (smooth_star hp))
  exact he.map (ptrAL.comp (Probe.split ι (Fin d) d m).toLinearMap)

omit [NeZero d] in
theorem analytic_response (h : SpectralJet X) (Q : RationalSquare V) (m : ℕ)
    [NeZero m] (c : Flows) {w : ℂ} (hw : Strip.inside w) :
    AnalyticAt ℂ (fun z => response Q m (X z) c) w := by
  let L := (encodeRegister ι d m).toLinearMap.toContinuousLinearMap
  apply (L.analyticAt _).comp
    (f:=fun z => ∑ n ∈ c.support, c n • (Complex.I • coefficient Q m (X z) n))
  apply Finset.analyticAt_fun_sum
  intro n _
  simp only [← Complex.coe_smul (c n)]
  exact (analyticAt_const (v:=(c n:ℂ))).smul ((analyticAt_const (v:=Complex.I)).smul
    ((h.endpoint Q m).analytic w hw n))

end SpectralJet

end Kpz.ThermalDefect
