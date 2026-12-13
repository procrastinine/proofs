module

public import Quench.Network.Vacuum

/-!
# A local spin insertion shifts one Fourier coordinate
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

variable [Fintype E] {P : Network J E} {s : ZMod Q}

variable {e : ℝ} {v : (J → ZMod Q) → ℂ}


variable (Ω : Ground P (ZMod Q)) {σ : ZMod Q → ℝ}

def spin (s a : R) := (ZMod.stdAddChar (s*a)).re

theorem spin_center (hs : s ≠ 0) : ∑ a, spin s a = 0 := by
  simp only [spin, mul_comm s, ← Complex.re_sum,
    AddChar.sum_mulShift s (ZMod.isPrimitive_stdAddChar Q),ite_eq_right hs,Nat.cast_zero,Complex.zero_re]

theorem spin_ne (s : R) : spin s ≠ 0 := by
  intro h
  simpa [spin] using congrFun h 0

def form (u v : X → ℂ) (s : R) (j : J) :=
  ∑ a, u a * ZMod.stdAddChar (s*a j) * v a

theorem form_smul (c : ℂ) (u v : X → ℂ) (s : R) (j : J) :
    form (c • u) v s j = c * form u v s j := by
  simp [form,mul_sum,mul_assoc]

def insertSpin (j : J) (s : R) (k : Sector J (0:R)) : Sector J s :=
  ⟨k.val + Pi.single j s,by rw [total_add,k.property,total_single,zero_add]⟩

theorem form_eq (O : Lowest P (0:R)) (v : X → ℂ) (s : R) (j : J) :
    form O.physical v s j = ∑ k, O.vec k * coeff v s (insertSpin j s k) := by
  simp only [form,Lowest.physical,wave_expansion,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [coeff,mulVec,dotProduct,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [entry,insertSpin,sum_left,mark]
  ring

theorem form_sum (x : X → ℝ) (s : R) :
    (∑ j, form (vac Ω) (fun a => (x a : ℂ)) s j).re = Ω.magnet (spin s) ⬝ᵥ x := by
  rw [Complex.re_sum]
  simp only [form,Complex.re_sum,vac,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,add_zero,sub_zero]
  rw [sum_comm]
  simp only [Ground.magnet,dotProduct,mulVec_diagonal,magnetization,spin,← sum_mul,
    mul_comm (Ω.x _)]

variable [Nonempty J]

theorem form_nonzero (hp : ∀ j, 0 < P.field j) (O : Lowest P (0:R)) {x : X → ℝ}
    (h : 0 < Ω.magnet (spin s) ⬝ᵥ x) : coeff (fun a => (x a:ℂ)) s ≠ 0 := by
  intro hz
  obtain ⟨c,hc,he⟩ := O.proportional Ω hp
  have hf (j : J) : form (vac Ω) (fun a => (x a:ℂ)) s j = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left hc
    rw [← form_smul,← he,form_eq,hz]
    simp
  rw [← form_sum] at h
  simp only [hf,sum_const_zero,Complex.zero_re] at h
  exact lt_irrefl _ h

end Quench.FK.Network.Fourier
end
