import Kpz.ThermalDefect.RectangularCoordinates
import Kpz.ThermalDefect.PathFamily

/-!
# Normalizing the gate on the product of highest vectors
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Yangian Kpz.Profile Kpz.Profile.Scatter
open Kpz.Profile.Scatter.Sectors Kpz.CurrentBound
open scoped Kronecker

namespace Kpz.ThermalDefect.Slots

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ] {n d a s b m : ℕ}
  [NeZero d] {S : Kpz.LaxFamily.Setting n d}
  (R : RectangleModule ι d a s) (D : RectangleModule κ d b m)

open Kpz.ThermalState.Fusion

namespace Rectangular

variable (hS : IsDefiningSU S) (ha : a ≤ d) (hb : b ≤ d)

omit [NeZero d] [Nonempty ι] [Nonempty κ] in
lemma top_vector :
    Extremal (diagonalAction R.X D.X) (pairVector R.ξ D.ξ)
      (fun i => (Levi.top a s b m i : ℂ)) where
  diag i := by
    rw [diagonalAction_tensor,R.toPrimitive.highest.diag,D.toPrimitive.highest.diag,
      Levi.top,Complex.ofReal_add,add_smul]
    exact congrArg₂ (· + ·) ((tensorLeft D.ξ).map_smul _ _) ((tensorRight R.ξ).map_smul _ _)
  kill i j hij := by
    rw [diagonalAction_tensor,R.toPrimitive.highest.kill i j hij,D.toPrimitive.highest.kill i j hij,
      show pairVector (0 : ι → ℂ) D.ξ = 0 from (tensorLeft D.ξ).map_zero,
      show pairVector R.ξ (0 : κ → ℂ) = 0 from (tensorRight R.ξ).map_zero,add_zero]

def root : Index R D :=
  ⟨_,pairVector R.ξ D.ξ,by
    intro hz
    have h := pairVector_norm R.ξ D.ξ
    rw [hz,dotProduct_zero,R.unit,D.unit,one_mul] at h
    exact zero_ne_one h,top_vector R D⟩

lemma at_root (i : Levi.Axis d a b) :
    (chart R D hS ha hb).pos (root R D) i = 0 := by
  change ⌊((Levi.top a s b m i.dst : ℂ)).re⌋₊ = 0
  simp [Levi.top,Scatter.level,not_lt.mpr i.hi,not_lt.mpr i.large]

lemma fixed :
    (spectrum R D hS ha hb).P (root R D) *ᵥ pairVector R.ξ D.ξ = pairVector R.ξ D.ξ :=
  fixes (top_vector R D)

def gate := spectralGate (spectrum R D hS ha hb) (chart R D hS ha hb)

lemma trivial (ht : a = 0 ∨ d ≤ a ∨ s = 0) : gate R D hS ha hb = fun _ => 1 := by
  have hp (j : Index R D) (i : Levi.Axis d a b) :
      (chart R D hS ha hb).pos j i = 0 := by
    change Levi.position j.val i = 0
    have he := (diagram R D ha hb j).bounded i
    have := i.lo
    have := i.hi
    have := i.dst.isLt
    omega
  funext z
  rw [gate,spectralGate,PairSpectrum.op]
  simpa only [rawComplex,hp,Finset.range_zero,Finset.prod_empty,Finset.prod_const_one,one_smul]
    using (spectrum R D hS ha hb).complete

theorem channel {p : ℕ} [NeZero p]
    (B : RectangleModule (Fin p) d b m) :
    TopChannel (unitScale S.V) (unitScale (B.aux S hS hb)) B.ξ R (gate R B hS ha hb) :=
  ⟨_,_,_,_,_,spectrum R B hS ha hb,chart R B hS ha hb,root R B,
    rectangle_shift hS R ha,matches_chart R B hS ha hb,phases R B hS ha hb,
    at_root R B hS ha hb,fixed R B hS ha hb,rfl⟩

end Rectangular
end Kpz.ThermalDefect.Slots
