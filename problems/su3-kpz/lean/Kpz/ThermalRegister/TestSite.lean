import Kpz.Yangian.CartanSquare
import Kpz.ThermalRegister.QuadraticSite

/-!
# Auxiliary representations for every passing two-site interaction

Normalize the generators and use the highest-weight reduction.
The two exceptional short-root representations have quadratic
auxiliary rows. Every other surviving case admits graded rows.
The normalization does not change the physical observable.
-/

noncomputable section
open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.ThermalCurrent Kpz.ThermalTransport
open Kpz.Setting Kpz.ThermalState Kpz.ThermalVertex Filter
open scoped Topology

namespace Kpz.Yangian.RootConstruction

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    [NeZero d] {η : Bond d} {k : Two d} {y v : Fin N → ℝ} {σ : ℝ}

open Kpz.ThermalCurrent.ShortRoot

theorem ShortSite.rows {S : Kpz.LaxFamily.Setting N d} (h : ShortSite S.V) :
    QuadraticSite S.V ∧ Nonempty (RationalSquare S.V) := by
  refine ⟨?_,h.rational⟩
  obtain ⟨_,J,_,R,ρ,x,fr,h⟩ := h
  rcases h with ⟨e,he,hx⟩|⟨e,he,hx⟩
  · exact g2_site fr e he hx
  exact f4_site fr e he hx

theorem rows_of_test (hd : 2 ≤ d) (hh : kᴴ = k) (hi : Invariant V k)
    (hy : y ≠ 0) (hσ : σ ≠ 0) (ht : Test V k σ (V.act y)) :
    ∃ (t : ℝ) (hp : 0 < t),
      GradedSite (Rescale.representation V hp.ne') ∨
      ShortSite (Rescale.representation V hp.ne') := by
  exact (square_of_test hd hh hi hy hσ ht).2

lemma graded_estimates (hg : GradedSite V) (hd : 2 ≤ d) (hh : kᴴ = k)
    (he : η.h = toCfg k) (hi : Invariant V k) (hy : y ≠ 0) (hσ : σ ≠ 0)
    (ht : Test V k σ (V.act y)) (hv : V.act v ≠ 0) (β : ℝ) :
    (GibbsLimit.canonical η β).PhysicalResponses (V.act v) (weight η (V.act v) σ β) ∧
    (GibbsLimit.canonical η β).PhysicalPackets (V.act v) := by
  obtain ⟨D,τ,A,X,hf⟩ := hg hd k hh hi y σ hy hσ ht
  have hV := singleSpin_of_local ht hi hh hy hσ
  have hu := graded_windows (β := β) X he hy ht hv hV hf (hf.gap hV)
  exact ⟨graph_responses _ X he hy ht hv hV hf.growth, hu.packets _ he hi hv⟩

/-- Both kinds of auxiliary rows supply the physical lower estimate. -/
theorem normalized_estimates (hd : 2 ≤ d) (hh : kᴴ = k) (he : η.h = toCfg k)
    (hi : Invariant V k) (hy : y ≠ 0) (hσ : σ ≠ 0) (ht : Test V k σ (V.act y))
    (rows : GradedSite V ∨ ShortSite V) (hv : V.act v ≠ 0) (β : ℝ) :
    (GibbsLimit.canonical η β).PhysicalResponses (V.act v) (weight η (V.act v) σ β) ∧
    ((GibbsLimit.canonical η β).PhysicalPackets (V.act v) ∨
      (ShortSite V ∧ QuadraticSite V ∧ Nonempty (RationalSquare V))) := by
  rcases rows with hg|hs
  · obtain ⟨hr,hp⟩ := graded_estimates hg hd hh he hi hy hσ ht hv β
    exact ⟨hr,Or.inl hp⟩
  obtain ⟨h,⟨Q⟩⟩ := ShortSite.rows (S:=ht.setting hd hh hi hy hσ) hs
  exact ⟨h.responses Q he hi hy hσ ht hv β,Or.inr ⟨hs,h,⟨Q⟩⟩⟩

end Kpz.Yangian.RootConstruction
