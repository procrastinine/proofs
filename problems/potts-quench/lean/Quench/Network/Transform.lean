module

public import Quench.Network.Waves

/-!
# A symmetric character table and Fourier inversion
-/

@[expose] public section
noncomputable section

open Finset

namespace Quench.FK.Network.Fourier

open scoped Classical
open Potts Matrix Filter Topology

variable {J E : Type*} {Q : ℕ} [NeZero Q] [Fintype J] [DecidableEq J]
local notation "R" => ZMod Q
local notation "X" => J → R

/-- We use the same table for synthesis and analysis. Applying it twice
introduces inversion of all residues and the size of the colour space. -/
def table (J : Type*) [Fintype J] (Q : ℕ) [NeZero Q] :
    Matrix (J → ZMod Q) (J → ZMod Q) ℂ := fun a k => wave k a

omit [DecidableEq J] in
theorem entry (x y : X) : table J Q x y = wave x y := symmetric y x

omit [DecidableEq J] in
theorem table_symm : (table J Q)ᵀ = table J Q := by
  ext i j
  exact symmetric i j

theorem inversion (v : X → ℂ) (k : X) :
    (table J Q *ᵥ (table J Q *ᵥ v)) (-k) = Fintype.card (X) * v k := by
  rw [mulVec_mulVec]
  have h (l : X) : (table J Q * table J Q) (-k) l =
      if k = l then (Fintype.card (X):ℂ) else 0 := by
    rw [Matrix.mul_apply]
    simp_rw [entry (-k)]
    exact orthogonal k l
  simp only [mulVec,dotProduct,h,ite_mul,zero_mul]
  simp

theorem table_injective : Function.Injective (fun v : X → ℂ => table J Q *ᵥ v) := by
  intro a b h
  funext k
  change table J Q *ᵥ a = table J Q *ᵥ b at h
  refine mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero : (Fintype.card (X) : ℂ) ≠ 0) ?_
  rw [← inversion a,← inversion b,h]

theorem at_zero (v : X → ℂ) : (table J Q *ᵥ v) 0 = ∑ a, v a := by
  simp [mulVec,dotProduct,table]

omit [DecidableEq J] [NeZero Q] in
theorem total_add (k l : X) : total (k+l) = total k + total l := by
  simp [total,sum_add_distrib]

omit [DecidableEq J] [NeZero Q] in
theorem total_neg (k : X) : total (-k) = -total k := by simp [total]

omit [DecidableEq J] [NeZero Q] in
theorem total_sub (k l : X) : total (k-l) = total k - total l := by
  simp [total,sum_sub_distrib]

end Quench.FK.Network.Fourier
end
