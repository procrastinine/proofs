module

public import Quench.Three.Characters.CentralCollision

/-!
# Associativity at a pair of translation phases

Opposite products determine two quadratics in the diagonal blocks.
Composing them in either order gives the same action on the
off-diagonal block. The coefficients may belong to a commutative
ring, so no cancellation of a polynomial in the central element
is needed.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.FourPhase.Central

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  {a b c d p q : A} {u v w x t r : R}

structure Pair (a b c d p q : A) (t u v w x r : R) : Prop where
  left : p*b = b
  right : b*q = b
  opposite_left : q*c = c
  opposite_right : c*p = c
  first : a*b = b*d + t • b
  second : c*a = d*c + t • c
  ab : r • (b*c) = a*a - u • a + v • p
  cd : r • (c*b) = d*d - w • d + x • q

namespace Pair

variable (h : Pair a b c d p q t u v w x r)
include h

theorem via_left :
    (2*t-u+w) • (a*b) = (x-v+t^2+w*t) • b := by
  have he : (a*a-u • a+v • p)*b = b*(d*d-w • d+x • q) := by
    rw [← h.ab,← h.cd,smul_mul_assoc,mul_smul_comm,mul_assoc]
  have hg : a*a*b = b*(d*d) + (2*t) • (a*b) - t^2 • b := by
    rw [mul_assoc,h.first,mul_add,mul_smul_comm,← mul_assoc,h.first,add_mul,
      smul_mul_assoc,mul_assoc]
    module
  rw [add_mul,sub_mul,smul_mul_assoc,smul_mul_assoc,h.left,hg,
    mul_add,mul_sub,mul_smul_comm,mul_smul_comm,h.right] at he
  rw [h.first] at he ⊢
  linear_combination (norm := module) he

theorem via_right :
    (2*t-u+w) • (c*a) = (x-v+t^2+w*t) • c := by
  have he : c*(a*a-u • a+v • p) = (d*d-w • d+x • q)*c := by
    rw [← h.ab,← h.cd,smul_mul_assoc,mul_smul_comm,mul_assoc]
  have hg : c*(a*a) = d*d*c + (2*t) • (c*a) - t^2 • c := by
    rw [← mul_assoc,h.second,add_mul,smul_mul_assoc,mul_assoc,h.second,mul_add,
      mul_smul_comm,← mul_assoc]
    module
  rw [mul_add,mul_sub,mul_smul_comm,mul_smul_comm,h.opposite_right,hg,
    add_mul,sub_mul,smul_mul_assoc,smul_mul_assoc,h.opposite_left] at he
  rw [h.second] at he ⊢
  linear_combination (norm := module) he

end Pair

theorem collision {l k l' k' : R}
    (h : k • (a*b) = l • b) (h' : k' • (c*a) = l' • c) :
    (k*l'-k'*l) • (c*b) = 0 := by
  have hx := congrArg (fun z => k' • (c*z)) h
  have hy := congrArg (fun z => k • (z*b)) h'
  simp only [smul_mul_assoc,mul_smul_comm,mul_assoc] at hx hy
  linear_combination (norm := module) hx - hy

end Quench.Potts.FourPhase.Central
