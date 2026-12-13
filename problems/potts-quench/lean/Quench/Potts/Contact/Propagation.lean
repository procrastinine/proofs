module

public import Quench.Potts.Contact.Difference

/-!
# A four-aspect sign propagates a positive weight to larger scales
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Contact

open Real ThermalTest

variable {a b d r x y : ℝ}

variable {F G : ℤ → ℝ}

namespace Sequence

variable (h : Sequence F G)
include h

theorem margin (hb : Range b) (hd : ∀ n, 0 ≤ difference F G b n) (n : ℤ) :
    0.0004*b*F n ≤ difference F G b n := by
  have hp := hb.pos
  refine le_of_mul_le_mul_left ?_ (show 0 < b^2 by positivity)
  linarith only [hd (n-1),h.increment hb n]

theorem descend (hb : Range b) (hd : ∀ n, 0 ≤ difference F G b n)
    (ha : Range a) (hab : a ≤ b) (he : b-a ≤ 0.0004) (n : ℤ) :
    0 ≤ difference F G a n := by
  have h₁ := h.margin hb hd n
  have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.pos.le hab 2) (h.nonneg n)
  have h₃ := mul_le_mul_of_nonneg_right
    (show b-a ≤ 0.0004*b by linarith [hb.1]) (h.pos n)
  unfold difference at *
  linarith only [h₁,h₂,h₃]

theorem apply_steps (m : ℕ) :
    ∀ b : ℝ, Range b → 1.12-b ≤ m*0.0004 → ∀ n, 0 ≤ difference F G b n := by
  induction m with
  | zero =>
    intro b hb he n
    rw [show b = 1.12 by push_cast at he; linarith [hb.2]]
    exact h.initial n
  | succ m ih =>
    intro b hb he
    push_cast at he
    have hx : b ≤ min 1.12 (b+0.0004) := le_min hb.2 (by linarith)
    have ha : Range (min 1.12 (b+0.0004)) := ⟨hb.1.trans hx,min_le_left _ _⟩
    have hg : 1.12-min 1.12 (b+0.0004) ≤ m*0.0004 := by
      rw [sub_le_comm]
      exact le_min (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by linarith)
    exact h.descend ha (ih _ ha hg) hb hx (by linarith [min_le_right (1.12:ℝ) (b+0.0004)])

theorem propagate (n : ℕ) :
    0.0004*F 0 ≤ (1.105^2)^n * F n := by
  have hd := h.apply_steps 38 _ Range.bottom (by norm_num)
  have h₁ := h.margin Range.bottom hd 0
  have h₂ := h.from_one Range.bottom n
  have h₃ := mul_le_mul_of_nonneg_left (h.upper n 1.105)
    (show 0 ≤ ((1.105:ℝ)^2)^n by positivity)
  linarith only [h₁,h₂,h₃]

end Sequence

end Quench.Potts.Contact
end
