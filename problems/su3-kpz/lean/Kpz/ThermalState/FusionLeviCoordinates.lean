import Kpz.ThermalState.FusionLeviTransfers

/-!
# Coordinates of rectangular tensor products

Only the highest weights that actually occur are needed. Their
coordinates along the mutually orthogonal roots are read directly
from the target entries of the weight.
-/

noncomputable section

open Kpz.Lax Matrix Equiv Finset Kpz.Profile.Scatter
open scoped BigOperators ComplexOrder

namespace Kpz.ThermalState.Fusion

variable {d b m : ℕ} {ψ : Cfg d (b*m) → ℂ}

namespace Levi

variable {a : ℕ} {w : Cfg d (b*m)} {p q : Fin (b*m)}

open Kpz.Profile Kpz.Yangian

variable {s : ℕ} {μ : Fin d → ℂ}

lemma lowering_source (x : Axis d a b → ℝ) (r : Axis d a b) :
    (roots d a b).lower x r.val = x r := by
  rw [LongRoots.lower,Finset.sum_apply,sum_eq_single r]
  · change x r * r.root r.val = _
    simp [Axis.root,(r.separate r).ne]
  · intro t _ ht
    change x t * t.root r.val = _
    have h : r.val ≠ t.val := fun e => ht (Subtype.ext e.symm)
    simp [Axis.root,h,(r.separate t).ne]
  · simp

lemma lowering_target (x : Axis d a b → ℝ) (r : Axis d a b) :
    (roots d a b).lower x r.dst = -x r := by
  rw [LongRoots.lower,Finset.sum_apply,sum_eq_single r]
  · change x r * r.root r.dst = _
    simp [Axis.root,(r.separate r).ne']
  · intro t _ ht
    change x t * t.root r.dst = _
    have h : r.dst ≠ t.dst := fun e => ht (Axis.injective e.symm)
    simp [Axis.root,h,(t.separate r).ne']
  · simp

theorem Weight.coordinates (h : Weight a s μ w) :
    (fun i => (μ i).re) =
      top a s b m - (roots d a b).lower (fun r => (position μ r : ℝ)) := by
  funext i
  rw [Pi.sub_apply]
  by_cases hl : ∃ r : Axis d a b, i = r.val
  · obtain ⟨r,rfl⟩ := hl
    rw [lowering_source,h.at_source]
  by_cases hr : ∃ r : Axis d a b, i = r.dst
  · obtain ⟨r,rfl⟩ := hr
    rw [lowering_target,h.at_target,h.amount]
    simp [top,Scatter.level,not_lt.mpr r.hi,not_lt.mpr r.large]
  push Not at hl hr
  rw [h.unchanged i hl hr,LongRoots.lower,Finset.sum_apply]
  refine (sub_zero _).symm.trans (congrArg (top a s b m i - ·) ?_)
  symm
  refine sum_eq_zero fun r _ => ?_
  change (position μ r : ℝ) * r.root i = 0
  simp [Axis.root,hl r,hr r]

structure Diagram (a s b m : ℕ) (μ : Fin d → ℂ) : Prop where
  real : ∀ i, μ i = ((μ i).re : ℂ)
  coordinates : (fun i => (μ i).re) =
    top a s b m - (roots d a b).lower (fun r => (position μ r : ℝ))
  bounded : ∀ r : Axis d a b, position μ r ≤ min s m

theorem diagram {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (R : RectangleModule ι d a s) (D : RectangleModule κ d b m) (ha : a ≤ d) (hb : b ≤ d)
    {z : ι × κ → ℂ} (hz : z ≠ 0) (hw : Extremal (diagonalAction R.X D.X) z μ) :
    Diagram a s b m μ := by
  obtain ⟨⟨_,h⟩,⟨_,g⟩⟩ := weights R D ha hb hz hw
  exact ⟨h.real,h.coordinates,h.bound g⟩

end Levi
end Kpz.ThermalState.Fusion
