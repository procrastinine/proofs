import Kpz.ThermalCurrent.VertexLaurentStart
import Kpz.ThermalCurrent.VertexLaurentWaveEnd

/-!
# The multiscale wave bound from the tracial estimate
-/

noncomputable section
set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate

namespace Kpz.ThermalCurrent

variable {α : Type} [Fintype α] [DecidableEq α]
    {N d s : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : ℝ}

open Kpz.Profile Kpz.ThermalRegister

namespace Laurent

variable {β γ δ : Type} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    {t k : ℕ}

open Kpz.Yangian.Mixed
open PowerSeries (coeff)

open ShortRoot

open Kpz.Lax Kpz.Profile.Cut Kpz.Rows.Finite

variable {m n : ℕ}

open Kpz.ThermalTransport.Auxiliary

variable [NeZero d] {T : Ladder V h} {Q : RationalSquare V} {u : ℝ}
    {A B D : List (Slot (T.rows Q) α)} {i j r : Slot (T.rows Q) α}


namespace Network

variable {W : Network (T.rows Q)}

open Dressing Kpz.Yangian.Cells Kpz.Yangian.Periodic Kpz.Yangian.Cells.Displacement
open Kpz.ThermalHierarchy Kpz.ThermalTransport Kpz.Setting

variable {c : Flows} [NeZero m] {η : Bond (d^m)} {R : Gate α (d^m)} {S : Gate β (d^m)}
    {U : Train η R} {U₁ : Train η S}


open Powers Kpz.ThermalState Filter Topology

variable {a M i r J : ℕ} {b w : ℝ}
    {G' : GibbsLimit η b} {x : G'.form.H} {F : ℕ → G'.form.H →L[ℂ] G'.form.H}
    {Y : Mat (Cfg d (m*2))} {B' : Budget η b}


lemma Realization.finish (h : W.Realization G' F x Y c B' a M M r w J)
    (hR : B'.Range a M r J) (ha : 1 ≤ a) (hM : 1 ≤ M) :
    ‖∑ j ∈ Finset.range J, ph w j • G'.form.T j (prodOp F (suffix a M M r) x)‖ ≤
      B'.constant * Real.sqrt J / (r:ℝ)^(a*(M-1)) := by
  obtain ⟨α,_,_,_,R,U,L,X,hU,_,_,hX,hC⟩ := h
  have hW := hC.wave hU.fixed (B'.dual_nonneg r) (slack_nonneg _ _ _) hR.wave_length
  exact (hX.physical.wave_norm hU.fixed hX.local_cut w J hW).trans (hR.wave_size ha hM)

def WaveEstimate (G' : GibbsLimit η b) (F : ℕ → G'.form.H →L[ℂ] G'.form.H)
    (x : G'.form.H) (a M : ℕ) (C : ℝ) : Prop :=
  ∀ p : ℕ, ∀ᶠ r : ℕ in atTop, ∀ (k : ℝ) (J : ℕ), J ≤ r^p →
    ‖∑ j ∈ Finset.range J, ph k j • G'.form.T j
      (prodOp F ((List.range M).map (fun i => (r^((a+2)*(i+2)),r^(2*a+1)))) x)‖ ≤
      C * Real.sqrt J / (r:ℝ)^(a*(M-1))

theorem wave_of_raw {H Z : ℝ} {v : One (d^m)} (W : Network (T.rows Q))
    (G' : GibbsLimit η b) (hc : η.Conserves v) (hw : width c ≤ m)
    (ha : 1 ≤ a) (hM : 1 ≤ M) (hh : 0 < H) (hz : 0 < Z)
    (hr : W.RawEstimate a M ((cellMap d m 2).symm (η.jcur2 v)) Z) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : ℕ → G'.form.H →L[ℂ] G'.form.H),
      (∀ᶠ s : ℕ in atTop, W.SmallGate G' F c H s) →
      WaveEstimate G' F (G'.averagedCurrent v) a M C := by
  obtain ⟨C,hx⟩ := W.realize_initial G' hc hw a M
  obtain ⟨B,hB,hZ,hT,he⟩ := budget_exists η b hh hz C
  refine ⟨B.constant,B.constant_pos,?_⟩
  intro F ht p
  rw [←hB] at ht
  rw [←hZ] at hr
  obtain ⟨N,hN⟩ := eventually_atTop.1 ht
  filter_upwards [B.ranges a M p,hr,eventually_ge_atTop N] with r hR hu hn
  intro k J hJ
  have hg := hR J hJ
  have hi := hx B hT he F r hg.radius.le k J
  have hl := hi.iterate hg hu (fun s hs => hN s (hn.trans hs))
  have hf := hl.finish hg ha hM
  rwa [suffix_all] at hf

end Network
end Laurent
end Kpz.ThermalCurrent
