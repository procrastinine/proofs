module

public import Quench.Potts.Marks.BoxFirst

/-!
# Reflections of the even array inside a square patch

The patch may be smaller than either period or wrap around either
seam. Its reflection about its own midpoint extends to a reflection
of the whole array.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.SpinTorus.BoxMark

open Heat
variable {C : Type*} {j n m : ℕ}
local notation "Box" => ArrayAt C j j

def flipTime (z : Box) : Box := fun i => z i.rev

def flipSpace (z : Box) : Box := fun i p => z i p.rev

theorem flipTime_twice (z : Box) : flipTime (flipTime z) = z := by
  funext i
  simp [flipTime]

theorem flipSpace_twice (z : Box) : flipSpace (flipSpace z) = z := by
  funext i p
  simp [flipSpace]

variable [NeZero n] [NeZero m]

def frame (j : ℕ) (x : ArrayAt C n m) : ArrayAt C j j :=
  fun i p => x (Fin.ofNat m i.val) (Fin.ofNat n p.val)

theorem atSite_zero (Y : BoxMark C j) (x : ArrayAt C n m) :
    Y.atSite 0 0 x = Y.read (frame j x) := by simp only [atSite,zero_add];rfl

def reflectRows (a : Fin m) : Equiv.Perm (ArrayAt C n m) :=
  (Equiv.subLeft a).symm.arrowCongr (Equiv.refl _)

omit [NeZero n] in
theorem frame_add (a b : ℕ) : Fin.ofNat m (a+b) = Fin.ofNat m a + Fin.ofNat m b :=
  Fin.ext (Nat.add_mod a b m)

theorem reflected_frame (x : ArrayAt C n m) :
    frame j (reflectRows (Fin.ofNat m (j-1)) x) = flipTime (frame j x) := by
  funext i p
  change x (Fin.ofNat m (j-1) - Fin.ofNat m i.val) _ = x (Fin.ofNat m i.rev.val) _
  rw [show j-1=i.rev.val+i.val by rw [Fin.val_rev];omega]
  rw [frame_add,add_sub_cancel_right]

variable [Fintype C] [DecidableEq C] [Nonempty C] {l : ℝ} {P : Bulk l} (D : Calibrated C P)

local notation "w₀" => weight (scale P) (bond l)

def patchSum (P : Bulk l) (n m : ℕ) [NeZero n] [NeZero m] (F : Box → ℝ) :=
  ∑ x : ArrayAt C n m, weight (scale P) (bond l) x * F (frame j x)

omit [Nonempty C] in
theorem patchSum_turn (P : Bulk l) (F : Box → ℝ) :
    patchSum P n m F = patchSum P m n (fun z => F (fun i p => z p i)) := by
  refine Fintype.sum_equiv (Twist.transposeArray (Fin m) (Fin n) C) _ _ fun x => ?_
  rw [weight_swap]
  rfl

include D

omit [NeZero n] in
theorem reflected_weight (a : Fin m) (x : ArrayAt C n m) :
    w₀ (reflectRows a x) = w₀ x := by
  rw [weight,weight,pathWeight,pathWeight]
  conv_rhs => rw [← Equiv.prod_comp (Equiv.subLeft (a-1))]
  refine prod_congr rfl fun i _ => ?_
  change transfer C n _ _ (x (a-i)) (x (a-finRotate m i)) =
    transfer C n _ _ (x (a-1-i)) (x (finRotate m (a-1-i)))
  rw [finRotate_apply,finRotate_apply,show a-(i+1) = a-1-i by abel,
    show a-1-i+1 = a-i by abel]
  exact congrArg (fun A => A (x (a-1-i)) (x (a-i))) (gram n (scale P) (bond_dual D)).symmetric

theorem patchSum_time (F : Box → ℝ) :
    patchSum P n m (fun z => F (flipTime z)) = patchSum P n m F := by
  unfold patchSum
  conv_rhs => rw [← Equiv.sum_comp (reflectRows (Fin.ofNat m (j-1)))]
  simp only [reflected_weight D,reflected_frame]

theorem patchSum_space (F : Box → ℝ) :
    patchSum P n m (fun z => F (flipSpace z)) = patchSum P n m F := by
  rw [patchSum_turn,patchSum_turn P F]
  exact patchSum_time D (fun z => F (fun i p => z p i))

end Quench.Potts.SpinTorus.BoxMark
