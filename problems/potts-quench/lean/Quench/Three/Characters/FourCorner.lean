module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-!
# Comparison of two matrix corners by associativity

In a decomposition into four eigenspaces, the modular relations
give a quadratic formula for each product of opposite off-diagonal
blocks. Multiplying such a pair by the first block again yields a
linear identity by associativity. Comparing it with any scalar model
whose corresponding entry is nonzero determines the action of a
diagonal block on that entry.
-/

@[expose] public section
noncomputable section

open Finset
namespace Quench.Potts.FourPhase

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]
  {t r u v w x : K} {a b c d P Q : A}

/-- The two diagonal equations are written with a common nonzero
normalization r. The argument never divides by either block. -/
structure Corner (t r u v w x : K) (a b c d P Q : A) : Prop where
  left : P*b = b
  right : b*Q = b
  transport : a*b = b*d+t • b
  first : r • (b*c) = a*a-u • a+v • P
  second : r • (c*b) = d*d-w • d+x • Q

theorem scalar_cancel {u : K} {X Y : A} (hu : u ≠ 0) (he : u • X = u • Y) : X = Y := by
  simpa only [inv_smul_smul₀ hu] using congrArg (fun s => u⁻¹ • s) he

namespace Corner

theorem identity (h : Corner t r u v w x a b c d P Q) :
    (2*t-u+w) • (b*d) = (x-v+u*t-t^2) • b := by
  have he : (a*a-u • a+v • P)*b = b*(d*d-w • d+x • Q) := by
    rw [← h.first,← h.second,smul_mul_assoc,mul_smul_comm,mul_assoc]
  have h₂ : a*a*b = b*(d*d) + (2*t) • (b*d) + t^2 • b := by
    rw [mul_assoc,h.transport,mul_add,mul_smul_comm,← mul_assoc,h.transport,
      add_mul,smul_mul_assoc,mul_assoc]
    module
  rw [add_mul,sub_mul,smul_mul_assoc,smul_mul_assoc,h.left,h₂,h.transport,
    mul_add,mul_sub,mul_smul_comm,mul_smul_comm,h.right] at he
  linear_combination (norm := module) he

theorem compare {a₀ b₀ c₀ d₀ : K} (h : Corner t r u v w x a b c d P Q)
    (h₀ : Corner t r u v w x a₀ b₀ c₀ d₀ 1 1) (hb : b₀ ≠ 0)
    (hn : 2*t-u+w ≠ 0) : b*d = d₀ • b ∧ a*b = a₀ • b := by
  have he := h₀.identity
  simp only [smul_eq_mul] at he
  rw [mul_comm b₀,← mul_assoc] at he
  have hs := mul_right_cancel₀ hb he
  have hd : b*d = d₀ • b := by
    apply scalar_cancel hn
    rw [h.identity,smul_smul,hs]
  have hg := h₀.transport
  rw [smul_eq_mul,mul_comm b₀,← add_mul] at hg
  refine ⟨hd,?_⟩
  rw [h.transport,hd,← add_smul,mul_right_cancel₀ hb hg]

end Corner

theorem diagonal_fixed {z : K} {s D : A} (hn : z ≠ 0) (hl : z^6 ≠ 1)
    (h₁ : D*(s*s) = D) (h₂ : z • (D*(s*s)) = (z⁻¹*z⁻¹) • (D*s)) :
    D = 0 := by
  rw [h₁] at h₂
  have hd : D*s = z^3 • D := by
    have hm := congrArg (fun y => z^2 • y) h₂
    rw [smul_smul,smul_smul,show z^2*(z⁻¹*z⁻¹)=1 by field_simp,one_smul,
      ← pow_succ] at hm
    exact hm.symm
  rw [← mul_assoc,hd,smul_mul_assoc,hd,smul_smul,← pow_add] at h₁
  apply scalar_cancel (sub_ne_zero.mpr hl)
  rw [sub_smul,one_smul,show z^6 • D = D from h₁,sub_self,smul_zero]

end Quench.Potts.FourPhase
end
