import Kpz.ThermalFlow.NormalizeFlow
import Kpz.ThermalFlow.SiteTransport

/-!
# From one ordered-charge test to transport for every spin component

A nontrivial finite-range interaction passes a test in a single
direction. This determines a hierarchy and a finite combination of
its charges. The same combination and the same exceptional set work
at all temperatures and for every nonzero spin direction, measured
in the original normalization.
-/

noncomputable section

open Matrix Finset Filter Topology Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite
open Kpz.ThermalState Kpz.ThermalHierarchy Kpz.ThermalCurrent Kpz.ThermalTransport
open scoped Kronecker

namespace Kpz.Yangian.Range

open Kpz.Setting Block Periodic RootConstruction

variable {N d m L : ℕ} [NeZero d] {G : LieAlg N} {V : Rep G (Fin d)}
    {A : Obs d (m+1)} {F : ∀ L, Obs d L} {v : Fin N → ℝ}


/-- The upper bounds and the linear floor in `SiteTransport` hold at
every real inverse temperature. The matched exponents hold away from
a single possible zero, which is common to all spin directions. -/
theorem Represents.transport (ha : Represents V A F) (hh : Aᴴ = A)
    (hz : ntr A = 0) (hv : V.act v ≠ 0) (hp : PairTest V F v) (hn : ¬ Ends F) :
    ∃ (t : ℝ) (ht : 0 < t) (Q : RationalSquare (Rescale.representation V ht.ne')) (c : Flows),
      c ≠ 0 ∧ width c ≤ m+1 ∧ Ends (fun L => F L - combination (Density Q) L c) ∧
      (Q.thermalZeros c).Subsingleton ∧ (0 ∈ Q.thermalZeros c ↔ c 0 = 0) ∧
      ∀ w : Fin N → ℝ, V.act w ≠ 0 → ∀ {n : ℕ} [NeZero n] (hc : width c + 1 ≤ n) (β : ℝ),
        ∃ (X : Spectrum) (Y : Correlation),
          SiteTransport A (V.act w) Q hc (t⁻¹ • w) β X Y ∧
          (β ∉ Q.thermalZeros c → Laws X Y) := by
  obtain ⟨t,ht,Q,hr,hu,c,⟨h0,hw,he⟩,_⟩ := ha.normalized hh hz hv hp hn
  have ho (w : Fin N → ℝ) (h : V.act w ≠ 0) :
      (Rescale.representation V ht.ne').act (t⁻¹ • w) ≠ 0 := by
    rw [Rescale.observable]
    exact h
  refine ⟨t,ht,Q,c,h0,hw,he,Q.thermalZeros_subsingleton h0,
    Q.thermalZeros_trace _ (ho v hv),?_⟩
  intro w hw' n _ hc β
  have H := site_transport hz ha.ends he hw h0 hr hu hc (ho w hw') β
  rw [Rescale.observable] at H
  exact ⟨_,_,H,H.laws⟩

end Kpz.Yangian.Range
