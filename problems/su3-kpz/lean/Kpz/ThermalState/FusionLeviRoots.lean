import Kpz.ThermalState.FusionLeviCounts
import Kpz.Yangian.RootCoordinates
import Kpz.Profile.ScatterQuadraticWeight

/-!
# Orthogonal roots for a pair of rectangles

A possible transfer joins positions reflected about the midpoint
of the two cuts. Its source lies below both cuts and its target
above both. The height of the root is the distance between them.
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

abbrev Axis (d a b : ℕ) :=
  {i : Fin d // i.val < a ∧ i.val < b ∧ a+b ≤ d+i.val}

namespace Axis

variable (r : Axis d a b)

def dst : Fin d := ⟨a+b-1-r.val.val,by have := r.property;omega⟩

lemma lo : r.val.val < a := r.property.1
lemma small : r.val.val < b := r.property.2.1

lemma hi : a ≤ r.dst.val := by
  have := r.property
  dsimp [dst]
  omega

lemma large : b ≤ r.dst.val := by
  have := r.property
  dsimp [dst]
  omega

lemma separate (t : Axis d a b) : r.val < t.dst :=
  show r.val.val < t.dst.val from r.lo.trans_le t.hi

lemma injective : Function.Injective (dst (d:=d) (a:=a) (b:=b)) := by
  intro i j he
  have hh := congrArg Fin.val he
  have h₁ := i.property
  have h₂ := j.property
  dsimp [dst] at hh
  exact Subtype.ext (Fin.ext (by omega))

def root : Fin d → ℝ := Pi.single r.val 1 - Pi.single r.dst 1

lemma dot (x : Fin d → ℝ) : x ⬝ᵥ r.root = x r.val - x r.dst := by
  rw [root,dotProduct_sub]
  simp [dotProduct,Pi.single_apply]

lemma norm : r.root ⬝ᵥ r.root = 2 := by
  rw [dot]
  have hn := (r.separate r).ne
  norm_num [root,Pi.single_apply,hn,hn.symm]

lemma orth (t : Axis d a b) (h : r ≠ t) : r.root ⬝ᵥ t.root = 0 := by
  rw [dot]
  have hn := (t.separate r).ne
  have hm := (r.separate t).ne
  have he : r.val ≠ t.val := fun hx => h (Subtype.ext hx)
  have hd : r.dst ≠ t.dst := fun hx => h (injective hx)
  simp [root,hn,hm.symm,he.symm,hd.symm]

end Axis

def roots (d a b : ℕ) : LongRoots (Axis d a b) (Fin d) :=
  ⟨Axis.root,Axis.norm,Axis.orth⟩

def top (a s b m : ℕ) (i : Fin d) : ℝ :=
  Scatter.level a s i + Scatter.level b m i

lemma charge (s m : ℕ) (r : Axis d a b) :
    top a s b m ⬝ᵥ (roots d a b).γ r = (s : ℝ) + m := by
  rw [show (roots d a b).γ r = r.root from rfl,r.dot]
  simp [top,Scatter.level,r.lo,r.small,not_lt.mpr r.hi,not_lt.mpr r.large]

lemma height (r : Axis d a b) :
    Sectors.halfSum d ⬝ᵥ (roots d a b).γ r = ((r.dst.val - r.val.val : ℕ) : ℝ) := by
  rw [show (roots d a b).γ r = r.root from rfl,r.dot]
  rw [Nat.cast_sub (show r.val.val ≤ r.dst.val from (r.separate r).le)]
  unfold Sectors.halfSum
  ring

lemma height_bounds (r : Axis d a b) :
    1 ≤ r.dst.val - r.val.val ∧ r.dst.val - r.val.val < d := by
  have h : r.val.val < r.dst.val := r.separate r
  omega

end Levi
end Kpz.ThermalState.Fusion
