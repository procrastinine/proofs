module

public import Quench.Bethe.Integrate

/-!
# Two real changes of basis for the four-colour ring

The summation over the second bit can be symmetric or antisymmetric.
An even arrow move at the seam interchanges the two choices of sign
in the Hamiltonian.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Bethe.Four

open Matrix Potts FK.Network.Fourier
open scoped Classical

variable {n : ℕ}

variable [NeZero n]

def cut (d : Bit) (j : Fin n) := if j = 0 then d else 0

def amplitude (d : Bit) (y : Arrows n) (b : Row n) : ℝ :=
  if horizontal y = gradient b then sign (d * (y.1 0 + b 0)) else 0

def overlap (d : Bit) : Matrix (Arrows n) (Spin n) ℝ :=
  fun y x => phase (vertical y) (fstRow x) * amplitude d y (sndRow x)

theorem odd_amplitude (d : Bit) (y : Arrows n) (b : Row n) (j : Fin n) :
    amplitude d (odd y j) b = amplitude d y (change b j) := by
  simp only [amplitude,odd_compatible]
  congr 1
  simp only [odd,change_apply]
  rw [add_right_comm,add_assoc]

theorem even_amplitude (d : Bit) (y : Arrows n) (b : Row n) (j : Fin n) :
    amplitude d (even y j) b = amplitude d y b * sign (cut d j) := by
  simp only [amplitude,horizontal_even]
  split_ifs
  · simp only [even,change_apply,← sign_add]
    rw [add_right_comm,mul_add]
    by_cases h : j=0
    · simp [h,cut]
    simp [h,Ne.symm h,cut]
  exact (zero_mul _).symm

theorem overlap_odd (d : Bit) (y : Arrows n) (x : Spin n) (j : Fin n) :
    overlap d (odd y j) x =
    phase (vertical y) (fstRow x) * amplitude d y (change (sndRow x) j) := by
  simp only [overlap,vertical_odd,odd_amplitude]

theorem overlap_even (d : Bit) (y : Arrows n) (x : Spin n) (j : Fin n) :
    overlap d (even y j) x =
    sign (high (x j)+high (x (prev j))+cut d j) * overlap d y x := by
  simp only [overlap,vertical_even,phase_change,even_amplitude,sign_add,fstRow,
    Function.comp_apply]
  ring

/-- Simultaneously reversing the untransformed spin fixes the
first overlap and negates the second. -/
def reverse (x : Spin n) : Spin n := join (fstRow x) (sndRow x + fun _ => 1)

theorem overlap_reverse (d : Bit) (y : Arrows n) (x : Spin n) :
    overlap d y (reverse x) = sign d * overlap d y x := by
  have h : gradient (fun _ : Fin n => 1) = 0 := funext fun _ => bit_twice 1
  simp only [overlap,reverse,fst_join,snd_join,amplitude,gradient_add,h,add_zero,
    Pi.add_apply,← add_assoc,mul_add,mul_one,sign_add]
  split_ifs <;> ring

theorem supported (d : Bit) (y : Arrows n) (x : Spin n) (j : Fin n)
    (h : overlap d y x ≠ 0) : (horizontal y j = 0 ↔ low (x j) = low (x (prev j))) := by
  have he : horizontal y = gradient (sndRow x) := by
    by_contra hh
    simp [overlap,amplitude,hh] at h
  rw [he,gradient]
  exact (bit_eq _ _).symm

end Quench.Bethe.Four
end
