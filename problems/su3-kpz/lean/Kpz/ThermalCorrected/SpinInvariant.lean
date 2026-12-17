import Kpz.ThermalCorrected.SpinMoment
import Mathlib.Tactic.FinCases

/-!
# Complete moment tensors of a Cartesian spin

The spin need not be irreducible. The weights of its summands
affect the coefficients only through the one-axis variance.
-/

noncomputable section
namespace Kpz.ThermalTransport.FiniteRow.SpinMoment

open Kpz.Yangian.Corrected Complex
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type*} [Ring A] [Algebra ℂ A]
variable {τ : A →ₗ[ℂ] ℂ} {x y z : A} {T : Cartesian A}

structure Invariant (τ : A →ₗ[ℂ] ℂ) (T : Cartesian A) : Prop where
  spin : Cartesian.Vector T T
  static : ∀ i, Static τ (T i)

def variance (τ : A →ₗ[ℂ] ℂ) (T : Cartesian A) := τ (T 2*T 2)

def orientation (v : ℂ) : Fin 3 → Fin 3 → Fin 3 → ℂ
  | 0,1,2 | 1,2,0 | 2,0,1 => v
  | 0,2,1 | 2,1,0 | 1,0,2 => -v
  | _,_,_ => 0

namespace Invariant

variable (h : Invariant τ T)
include h

theorem first (i : Fin 3) : τ (T i) = 0 := by
  fin_cases i
  · exact (h.static 1).one h.spin.yz
  · exact (h.static 2).one h.spin.zx
  · exact (h.static 0).one h.spin.xy

theorem second (i j : Fin 3) :
    τ (T i*T j) = if i = j then variance τ T else 0 := by
  have h₀ : τ (T 0*T 0) = variance τ T := ((h.static 1).same h.spin.yz h.spin.xy).symm
  have h₁ : τ (T 1*T 1) = variance τ T := (h.static 0).same h.spin.xy h.spin.zx
  have h₂ := (h.static 0).two h.spin.xy
  have h₃ := (h.static 1).two h.spin.yz
  have h₄ := (h.static 2).two h.spin.zx
  have h₅ := ((h.static 0).roll _).trans h₂
  have h₆ := ((h.static 1).roll _).trans h₃
  have h₇ := ((h.static 2).roll _).trans h₄
  fin_cases i <;> fin_cases j <;> simp [h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇]
  rfl

theorem repeated (i k : Fin 3) : τ (T k*(T i*T i)) = 0 := by
  fin_cases i <;> fin_cases k
  · exact (h.static 1).cube (h.static 2) h.spin.yz h.spin.xy
  · exact (h.static 0).repeat (show ⁅T 0,-T 2⁆ = I • T 1 by rw [lie_neg,lie_skew,h.spin.zx])
  · exact (h.static 0).repeat h.spin.xy
  · exact (h.static 1).repeat h.spin.yz
  · exact (h.static 2).cube (h.static 0) h.spin.zx h.spin.yz
  · exact (h.static 1).repeat (show ⁅T 1,-T 0⁆ = I • T 2 by rw [lie_neg,lie_skew,h.spin.xy])
  · exact (h.static 2).repeat (show ⁅T 2,-T 1⁆ = I • T 0 by rw [lie_neg,lie_skew,h.spin.yz])
  · exact (h.static 2).repeat h.spin.zx
  · exact (h.static 0).cube (h.static 1) h.spin.xy h.spin.zx


theorem cycle (i j k : Fin 3) : τ (T i*(T j*T k)) = τ (T j*(T k*T i)) := by
  rw [(h.static i).roll,mul_assoc]

theorem third (i j k : Fin 3) :
    τ (T i*(T j*T k)) = orientation (I*variance τ T/2) i j k := by
  have h₁ (a b) : τ (T a*(T b*T a)) = 0 := (h.cycle a b a).trans (h.repeated a b)
  have h₂ (a b) : τ (T a*(T a*T b)) = 0 := (h.cycle a a b).trans (h₁ a b)
  have h₃ : τ (T 0*(T 1*T 2)) = I*variance τ T/2 :=
    oriented (h.static 0) (h.static 1) h.spin.xy
  have h₄ : τ (T 0*(T 2*T 1)) = -(I*variance τ T/2) := by
    rw [← h₃]
    exact eq_neg_of_add_eq_zero_right ((h.static 0).anticommute h.spin.xy)
  have h₅ := (h.cycle 2 0 1).trans h₃
  have h₆ := (h.cycle 1 2 0).trans h₅
  have h₇ := (h.cycle 1 0 2).trans h₄
  have h₈ := (h.cycle 2 1 0).trans h₇
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [orientation,h.repeated,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈]

end Invariant

end Kpz.ThermalTransport.FiniteRow.SpinMoment
