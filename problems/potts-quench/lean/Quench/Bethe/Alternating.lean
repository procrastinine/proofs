module

public import Quench.Bethe.Bits

/-!
# Alternating pairs on the ring of arrows

A vertical pair belongs to a single Potts site. A horizontal pair
straddles the bond ending at that site. Its label is the sum of
the two arrows plus one, so zero denotes an unlike pair.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Bethe.Four

open Matrix Potts FK.Network.Fourier
open scoped Classical

variable {n : ℕ}

def prev (i : Fin n) : Fin n := (finRotate n).symm i

def vertical (y : Arrows n) : Row n := fun i => y.1 i + y.2 i + 1
def horizontal (y : Arrows n) : Row n := fun i => y.1 i + y.2 (prev i) + 1
def gradient (v : Row n) : Row n := fun i => v i + v (prev i)

def odd (y : Arrows n) (j : Fin n) : Arrows n := (change y.1 j,change y.2 j)
def even (y : Arrows n) (j : Fin n) : Arrows n := (change y.1 j,change y.2 (prev j))

@[simp] theorem odd_twice (y : Arrows n) (j : Fin n) : odd (odd y j) j = y := by
  simp [odd]
@[simp] theorem even_twice (y : Arrows n) (j : Fin n) : even (even y j) j = y := by
  simp [even]

theorem bit_pair (u v i j : Bit) : u+i+(v+j) = u+v+(i+j) := by abel
@[simp] theorem vertical_odd (y : Arrows n) (j : Fin n) : vertical (odd y j) = vertical y := by
  funext i
  simp only [vertical,odd,change_apply]
  rw [bit_pair,bit_twice,add_zero]

@[simp] theorem horizontal_even (y : Arrows n) (j : Fin n) :
    horizontal (even y j) = horizontal y := by
  funext i
  have h : prev i = prev j ↔ i=j := (finRotate n).symm.injective.eq_iff
  simp only [horizontal,even,change_apply,h]
  rw [bit_pair,bit_twice,add_zero]

theorem horizontal_odd (y : Arrows n) (j : Fin n) :
    horizontal (odd y j) = horizontal y + gradient (Pi.single j 1) := by
  funext i
  simp only [horizontal,odd,change,gradient,Pi.add_apply]
  abel

theorem vertical_even (y : Arrows n) (j : Fin n) :
    vertical (even y j) = change (change (vertical y) j) (prev j) := by
  funext i
  simp only [vertical,even,change,Pi.add_apply]
  abel

theorem gradient_add (u v : Row n) : gradient (u+v) = gradient u + gradient v := by
  funext i
  exact bit_pair _ _ _ _

theorem gradient_cancel (v : Row n) : gradient v + gradient v = 0 :=
  funext fun i => bit_twice (gradient v i)

theorem odd_compatible (y : Arrows n) (j : Fin n) (v : Row n) :
    horizontal (odd y j) = gradient v ↔ horizontal y = gradient (change v j) := by
  rw [change,gradient_add,horizontal_odd,← eq_sub_iff_add_eq,sub_eq_add_neg,
    neg_eq_iff_add_eq_zero.mpr (gradient_cancel _)]

theorem vertical_zero (y : Arrows n) (j : Fin n) :
    vertical y j = 0 ↔ y.1 j ≠ y.2 j := by
  rw [vertical,bit_flip,← bit_eq]

theorem horizontal_zero (y : Arrows n) (j : Fin n) :
    horizontal y j = 0 ↔ y.1 j ≠ y.2 (prev j) := by
  rw [horizontal,bit_flip,← bit_eq]

def number (v : Row n) := ∑ i, (v i).val
def balanced (y : Arrows n) : Prop := number y.1 + number y.2 = n

theorem total_horizontal (y : Arrows n) (hy : balanced y) :
    total (horizontal y) = 0 := by
  have he : (∑ i, y.2 (prev i)) = ∑ i, y.2 i :=
    Equiv.sum_comp (finRotate n).symm _
  have h (v : Row n) : (∑ i, v i) = (number v : Bit) := by
    simp [number]
  simp only [total,horizontal,sum_add_distrib,he,h y.1,h y.2,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,← Nat.cast_add]
  rw [show number y.1 + number y.2 + n = n+n by rw [hy], Nat.cast_add,bit_twice]

theorem number_change (u : Row n) (j : Fin n) :
    number (change u j) + (u j).val = number u + (u j+1).val := by
  unfold number
  rw [← add_sum_erase _ _ (mem_univ j),← add_sum_erase _ (fun i => (u i).val) (mem_univ j)]
  have h := sum_congr (s₁ := univ.erase j) (s₂ := univ.erase j) rfl
    (f := fun i => (change u j i).val) (g := fun i => (u i).val)
    (fun i hi => by simp [change_apply,(mem_erase.mp hi).1])
  rw [h,change_apply,ite_eq_left rfl]
  omega

private theorem complement {u v : Bit} (h : u ≠ v) : u+1 = v := by
  rw [bit_flip] at h
  rw [← h,← add_assoc,bit_twice,zero_add]

theorem odd_balanced {y : Arrows n} {j : Fin n} (h : vertical y j = 0) (hy : balanced y) :
    balanced (odd y j) := by
  have hu := (vertical_zero y j).mp h
  have h₁ := number_change y.1 j
  have h₂ := number_change y.2 j
  rw [complement hu] at h₁
  rw [complement hu.symm] at h₂
  change number (change y.1 j) + number (change y.2 j) = n
  unfold balanced at hy
  omega

theorem even_balanced {y : Arrows n} {j : Fin n} (h : horizontal y j = 0) (hy : balanced y) :
    balanced (even y j) := by
  have hu := (horizontal_zero y j).mp h
  have h₁ := number_change y.1 j
  have h₂ := number_change y.2 (prev j)
  rw [complement hu] at h₁
  rw [complement hu.symm] at h₂
  change number (change y.1 j) + number (change y.2 (prev j)) = n
  unfold balanced at hy
  omega

end Quench.Bethe.Four
end
