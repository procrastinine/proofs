import Kpz.YangianCorrected.PairUnitary
import Kpz.ThermalVertex.Poincare

/-!
# Exact commutation on disjoint physical intervals

Two register matrices commute on the common system if the physical
blocks of either commute with the generators of the other.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.Yangian Kpz.ThermalState.Fusion Kpz.ThermalVertex
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.Yangian.Corrected.Symmetric.Pair
open Fundamental Fundamental.Braid Kpz.Rows.Finite
attribute [local instance 100] LieRing.ofAssociativeRing
variable {s t : ℕ}

open Mixed PowerSeries Kpz.Profile.Cut

variable {α : Type} [Fintype α] [DecidableEq α]
variable {q j : Triple (Mat α)} {M : ℕ → Block (Mat α)}


open Kpz.ThermalTransport.Auxiliary

lemma passive_block {β : Type} [Fintype β] [DecidableEq β]
    {X : PairM β α} {Y : Mat α} (h : Commute X (siteHom β α Y)) (a b : β) :
    Commute (Kpz.ThermalTransport.Auxiliary.block a b X) Y := by
  have he := congrArg (Kpz.ThermalTransport.Auxiliary.block a b) h.eq
  rw [ThermalVertex.block_l,ThermalVertex.block_r] at he
  exact he

lemma split_commute {β γ : Type} [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] {X : PairM β α} {Y : PairM γ α}
    (hc : ∀ a b, Commute (siteHom γ α (Kpz.ThermalTransport.Auxiliary.block a b X)) Y) :
    Commute (Mixed.left β γ α X) (Mixed.right β γ α Y) := by
  rw [decompose X,map_sum]
  refine Commute.sum_left _ _ _ fun a _ => ?_
  rw [map_sum]
  refine Commute.sum_left _ _ _ fun b _ => ?_
  rw [map_mul,Mixed.left,extend_siteHom,extend_auxHom]
  apply Commute.mul_left
  · have he := (hc a b).map (Mixed.right β γ α)
    rw [Mixed.right,extend_siteHom] at he
    exact he
  · apply Mixed.ext_entry
    intro i k
    rw [entry_aux_mul,entry_mul_aux,Mixed.right,entry_extend]
    exact aux_site_comm _ _

variable {U : ℂ → PairM (SymIdx 2 s) α} {V : ℂ → PairM (SymIdx 2 t) α}
    {D : ℝ} {p : ℕ} {r l : Triple (Mat α)} {N : ℕ → Block (Mat α)}
    {z : ℂ}

lemma disjoint (hm : Solution q j M) (hn : Solution r l N)
    (hc : Compact q j) (hd : Compact r l)
    (h₁ : Apart q r) (h₂ : Apart q l) (h₃ : Apart j r) (h₄ : Apart j l)
    (hu : Approximation M p s D U) (hv : Approximation N p t D V) (hz : ‖z‖ ≤ 1/2) :
    Commute (Mixed.left (SymIdx 2 s) (SymIdx 2 t) α (U z))
      (Mixed.right (SymIdx 2 s) (SymIdx 2 t) α (V z)) := by
  apply split_commute
  intro a b
  apply hv.passive hn hd _ _ hz
  · intro i
    exact passive_block (hu.passive hm hc
      (fun i' => h₁.symm.mul i i') (fun i' => h₃.symm.mul i i') hz).symm _ _
  · intro i
    exact passive_block (hu.passive hm hc
      (fun i' => h₂.symm.mul i i') (fun i' => h₄.symm.mul i i') hz).symm _ _

end Kpz.Yangian.Corrected.Symmetric.Pair

