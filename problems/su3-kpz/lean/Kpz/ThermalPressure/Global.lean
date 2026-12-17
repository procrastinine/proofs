import Kpz.ThermalPressure.Wide

/-!
# Uniform larger-domain estimates from spectral charts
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
open Kpz.Profile Kpz.Profile.Cut Kpz.ThermalState.Fusion
open Kpz.ThermalHierarchy Kpz.Profile.Cut.Jet
variable {N m : ℕ} [NeZero m] {G : LieAlg N} {V : LaxFamily.Rep G (Fin d)}
    {Q : RationalSquare V} {c : Flows} {U : ℂ → Term α d} {w : ℂ}
variable {k : ℕ} {i : RowIndex k} {L : Line Q m} {D : ℝ}

variable {site : RowIndex k} {atoms : AtomTable} {edge : ℕ → ℂ → ℂ}
    {rows : RowIndex k → SpectralRow Q} {b : ℂ} {A : ∀ i, Rep G (rows i).Aux}
    {r C t : ℝ}

theorem ExtendedJet.asymptotic (h : ExtendedJet rows A m)
    (ht : ∀ i j l, ntr ((A i).T j * (A i).T l) = if j=l then (variance i:ℂ)*b else 0)
    {M : Family k} (hl : SiteLaw rows M) (L : Line Q m) (t : ℝ) (j : Fin 3) :
    ConeBound (profile (ratios L rows) t j) (series (endEnergy L b) t j) := by
  obtain ⟨D,W,hD,hx⟩ := h
  choose X hs he using hx
  obtain ⟨r,C,hc⟩ := common_disk
    (affineBond (Q.cellEnergy L.base) (Q.cellEnergy L.direction) t) (Q.cellEnergy L.direction)
  let K := 2*rateCost L t*D
  let Y : Family k := fun i z => output (curveGauge L t (X i) z) j
  have hK : 0 < K := by unfold K;have := rateCost_pos L t;positivity
  refine ⟨Y,pricing r C K 1,max W (max (16*C*K) 4),
    pricing_nonneg hc.radius hc.cost hK,fun i w hw hv => ?_⟩
  obtain ⟨hW,hv⟩ := max_le_iff.mp hv
  obtain ⟨hk,h₄⟩ := max_le_iff.mp hv
  obtain ⟨ha,hb⟩ := he i w hw hW
  obtain ⟨hh,hn,hu⟩ := output_estimate hc (ht i) hb hD hk h₄ j
  exact ⟨curveGauge_analytic hc ha hh hn j,fun hi =>
    curveGauge_agrees hl hc hi (hs i w hi) hh.le j,hu⟩

theorem chart_asymptotic {D : ℕ} (h : ∀ i, Chart (rows i) (A i) i D)
    (ht : ∀ i j l, ntr ((A i).T j * (A i).T l) = if j=l then (variance i:ℂ)*b else 0)
    {M : Family k} (hl : SiteLaw rows M) (L : Line Q m) (t : ℝ) (j : Fin 3) :
    ConeBound (profile (ratios L rows) t j) (series (endEnergy L b) t j) :=
  (chart_extension h m).asymptotic ht hl L t j

end Kpz.ThermalPressure
