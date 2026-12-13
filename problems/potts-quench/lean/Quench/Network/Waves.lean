module

public import Quench.Network.Symmetry
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Cyclic spin waves for an arbitrary integer number of colours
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

def wave (k a : X) : ℂ := ZMod.stdAddChar (∑ j, k j * a j)

def total (k : X) := ∑ j, k j

omit [DecidableEq J] in
theorem symmetric (k a : X) : wave k a = wave a k := by
  simp only [wave,mul_comm]

omit [DecidableEq J] in
theorem sum_left (k l a : X) : wave (k + l) a = wave k a * wave l a := by
  simp only [wave,Pi.add_apply,add_mul,sum_add_distrib,AddChar.map_add_eq_mul]

omit [DecidableEq J] in
theorem sum_right (k a b : X) : wave k (a + b) = wave k a * wave k b := by
  simp only [wave,Pi.add_apply,mul_add,sum_add_distrib,AddChar.map_add_eq_mul]

omit [DecidableEq J] in
@[simp] theorem zero_left (a : X) : wave 0 a = 1 := by simp [wave]

omit [DecidableEq J] in
@[simp] theorem zero_right (a : X) : wave a 0 = 1 := by simp [wave]

theorem mark (j : J) (c : R) (a : X) :
    wave (Pi.single j c) a = ZMod.stdAddChar (c * a j) := by
  unfold wave
  rw [sum_eq_single j]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  simp

omit [DecidableEq J] in
theorem rotate (k a : X) (b : R) :
    wave k (fun j => a j+b) = ZMod.stdAddChar (total k*b) * wave k a := by
  simp only [wave,total,mul_sum,mul_add,sum_add_distrib,AddChar.map_add_eq_mul,mul_comm]

omit [NeZero Q] in
theorem total_single (j : J) (c : R) : total (Pi.single j c) = c := by
  simp [total,Pi.single_apply]

theorem complete (k : X) :
    ∑ a, wave k a = if k = 0 then (Fintype.card (X) : ℂ) else 0 := by
  by_cases hk : k = 0
  · simp [hk]
  simp only [hk,ite_false]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hk
  have hn : wave k (Pi.single i 1) ≠ 1 := by
    rw [symmetric,mark,one_mul,← (ZMod.stdAddChar (N := Q)).map_zero_eq_one]
    exact fun h => hi (ZMod.injective_stdAddChar h)
  have h : wave k (Pi.single i 1) * ∑ a, wave k a = 1 * ∑ a, wave k a := by
    rw [one_mul,mul_sum]
    simp only [← sum_right]
    exact Equiv.sum_comp (Equiv.addLeft (Pi.single i 1)) (wave k)
  exact (mul_eq_mul_right_iff.mp h).resolve_left hn

theorem orthogonal (k l : X) :
    ∑ a, wave (-k) a * wave l a = if k = l then (Fintype.card (X) : ℂ) else 0 := by
  simp only [← sum_left,complete,neg_add_eq_zero]

theorem single_orthogonal (a b : R) :
    ∑ u, ZMod.stdAddChar (u * (a - b)) = (q R:ℂ) * (δ a b : ℂ) := by
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar Q)]
  by_cases h : a = b <;> simp [δ,sub_eq_zero,h,q]

end Quench.FK.Network.Fourier
end
