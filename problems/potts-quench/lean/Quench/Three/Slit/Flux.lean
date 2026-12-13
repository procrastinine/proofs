module

public import Quench.Three.Slit.Square

/-!
# Cancellation over an integer rectangle

Record four numbers at every elementary square. Adding the horizontal
boundary readings and subtracting the vertical ones cancels all interior
contributions exactly, leaving the four exposed sides.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Slit

variable {x y n : ℤ}

theorem interval_left (h : x ≤ y) (f : ℤ → ℝ) :
    ∑ i ∈ Icc x y, f i = f x + ∑ i ∈ Ico x y, f (i+1) := by
  have he : Icc x y = insert x (Ico (x+1) (y+1)) := by
    ext i
    simp
    omega
  rw [sum_Ico_add',he,sum_insert]
  simp

theorem interval_right (h : x ≤ y) (f : ℤ → ℝ) :
    ∑ i ∈ Icc x y, f i = f y + ∑ i ∈ Ico x y, f i := by
  have he : Icc x y = insert y (Ico x y) := by
    ext i
    simp
    omega
  rw [he,sum_insert]
  simp

theorem telescope (h : x ≤ y) (f : ℤ → ℝ) :
    ∑ i ∈ Ico x y, (f (i+1)-f i) = f y - f x := by
  rw [sum_sub_distrib]
  linarith [interval_left h f,interval_right h f]

theorem sides (hn : 0 < n) (f g : ℤ → ℝ) :
    ∑ i ∈ I n, (f i + g (i-1)) =
      f n + g (-n-1) + ∑ i ∈ J n, (f i + g i) := by
  have h : -n ≤ n := by omega
  rw [I, J, sum_add_distrib, interval_right h f, interval_left h (fun i => g (i-1)),
    sum_add_distrib]
  simp only [add_sub_cancel_right]
  ring

theorem flux (hn : 0 < n) (p q s t : ℤ → ℤ → ℝ) :
    (∑ i ∈ J n, ∑ j ∈ I n, (p i j + q i j + (s i (j-1) + t i (j-1)))) +
      (∑ i ∈ I n, ∑ j ∈ J n, (-(q (i-1) j + t (i-1) j) - (p i j + s i j))) =
    (∑ i ∈ J n, (p i n + q i n + (s i (-n-1) + t i (-n-1)))) -
      (∑ j ∈ J n, (p n j + s n j + (q (-n-1) j + t (-n-1) j))) := by
  have hh (i : ℤ) :
      ∑ j ∈ I n, (p i j + q i j + (s i (j-1) + t i (j-1))) =
        p i n + q i n + (s i (-n-1) + t i (-n-1)) +
          ∑ j ∈ J n, (p i j + q i j + (s i j + t i j)) :=
    sides hn (fun j => p i j + q i j) (fun j => s i j + t i j)
  have hv (j : ℤ) :
      ∑ i ∈ I n, (-(q (i-1) j + t (i-1) j) - (p i j + s i j)) =
        -(p n j + s n j + (q (-n-1) j + t (-n-1) j)) -
          ∑ i ∈ J n, (p i j + q i j + (s i j + t i j)) := by
    have h := sides hn (fun i => p i j + s i j) (fun i => q i j + t i j)
    simp only [sum_add_distrib, sum_sub_distrib,sum_neg_distrib] at h ⊢
    linarith
  conv_lhs => rhs; rw [sum_comm]
  simp only [hh,hv]
  rw [sum_add_distrib, sum_sub_distrib, sum_neg_distrib]
  conv_lhs => rhs; rhs; rw [sum_comm]
  ring

end Quench.Potts.Three.Slit
