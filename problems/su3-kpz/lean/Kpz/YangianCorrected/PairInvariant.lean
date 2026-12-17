import Kpz.YangianCorrected.PairControl

/-!
# Common total-spin invariance in the analytic interchange estimate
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


open Doublet

def totalAux (α : Type) [Fintype α] [DecidableEq α] (s t : ℕ) :=
  firstTwo (SymIdx 2 s) (SymIdx 2 t) α ∘ auxiliarySpin s t

def totalPhys (s t : ℕ) (Q : Cartesian (Mat α)) :=
  lastOnly (SymIdx 2 s) (SymIdx 2 t) α ∘ Q

lemma total_bound (α : Type) [Fintype α] [DecidableEq α]
    (hs : 2*t ≤ s) (ht : 2 ≤ t) (i : Fin 3) :
    ‖totalAux α s t i‖ ≤ 2 * ((s:ℝ)-t) :=
  (norm_aux _).trans (norm_auxiliary hs ht i)

lemma full_cas (α : Type) [Fintype α] [DecidableEq α] (s t : ℕ) :
    Doublet.casimir (totalAux α s t) =
      firstTwo _ _ α (Doublet.casimir (auxiliarySpin s t)) := by
  simp only [Doublet.casimir,totalAux,map_sum,map_mul,Function.comp_apply]

lemma full_right (α : Type) [Fintype α] [DecidableEq α]
    (hs : t ≤ s) (i : Fin (t+1)) :
    Doublet.casimir (totalAux α s t) * panel α s t i =
      (totalCas ((s:ℝ)-t) i:ℂ) • panel α s t i := by
  rw [full_cas,panel,Function.comp_apply,← map_mul,on_sector hs,map_smul]

lemma full_left (α : Type) [Fintype α] [DecidableEq α]
    (hs : t ≤ s) (i : Fin (t+1)) :
    panel α s t i * Doublet.casimir (totalAux α s t) =
      (totalCas ((s:ℝ)-t) i:ℂ) • panel α s t i := by
  rw [full_cas,panel,Function.comp_apply,← map_mul,sector_on hs,map_smul]

lemma sector_equivariant (hs : t ≤ s) (i : Fin (t+1)) (a : Fin 3) :
    Commute (auxiliarySpin s t a) (sector s t i) := by
  apply commute_basis _ a
  rw [auxiliarySpin,basis_cartesian]
  exact (sector_ladder hs).comm i

lemma panel_equivariant (hs : t ≤ s) (Q : Cartesian (Mat α))
    (i : Fin (t+1)) (a : Fin 3) :
    Commute (totalAux α s t a + totalPhys s t Q a) (panel α s t i) :=
  ((sector_equivariant hs i a).map (firstTwo _ _ α)).add_left (comm_pair _ _).symm

variable {Q : Cartesian (Mat α)} {D : ℝ} {p : ℕ}
variable {U : ℂ → PairM (SymIdx 2 s) α} {V : ℂ → PairM (SymIdx 2 t) α}

def inOrder (U : ℂ → PairM (SymIdx 2 s) α) (V : ℂ → PairM (SymIdx 2 t) α) (z : ℂ) :=
  Mixed.left (SymIdx 2 s) (SymIdx 2 t) α (U z) *
  Mixed.right (SymIdx 2 s) (SymIdx 2 t) α (V z)

def reversed (U : ℂ → PairM (SymIdx 2 s) α) (V : ℂ → PairM (SymIdx 2 t) α) (z : ℂ) :=
  Mixed.right (SymIdx 2 s) (SymIdx 2 t) α (V z) *
  Mixed.left (SymIdx 2 s) (SymIdx 2 t) α (U z)

lemma invariant_product (hm : Solution (Cartesian.basis Q) j M)
    (hq : ∀ i, (Q i)ᴴ = Q i)
    (hu : Approximation M p s D U) (hv : Approximation M p t D V)
    {z : ℂ} (hz : ‖z‖ ≤ 1/2) (a : Fin 3) :
    Commute (totalAux α s t a + totalPhys s t Q a) (inOrder U V z) := by
  rw [totalAux,Function.comp_apply,auxiliary_eq]
  exact ((left_commutes (spin t a) (hu.rotates hm hq hz a).symm).mul_left
    (right_commutes (spin s a) (hv.rotates hm hq hz a).symm)).symm

end Kpz.Yangian.Corrected.Symmetric.Pair

