import Gacs.ProtectedLine

/-!
# Bulk readout from a single line

We allow an arbitrary hidden state and a different transition law at each
pulse. The two requirements are preservation of the legal pulse histories
and a uniform lower chance for each specified site to be occupied.
-/

noncomputable section

open Finset Gacs.Readout Gacs.Readout.Square

namespace Gacs.Growth

variable {m : ℕ} [NeZero m] {X : Type*} [Fintype X]

structure PulseStep (a : X → Board m) (b : ℝ) (p : X → ℝ) where
  move : X → X → ℝ
  pos : ∀ x y, 0 ≤ move x y
  mass : ∀ x, ∑ y, move x y = p x
  support : ∀ x y, move x y ≠ 0 → Pulse (a x) (a y)
  chance : ∀ x z, b * p x ≤ ∑ y with a y z = true, move x y

namespace PulseStep

variable {a : X → Board m} {b : ℝ} {q : X → ℝ}

def step (r : PulseStep a b q) (i j : ZMod m) (hcol : ∀ x, column i (a x)) :
    Advance (fun x => need i j (a x)) b q where
  move := r.move
  pos := r.pos
  mass := r.mass
  safe x y h := (r.support x y h).never_loses (hcol x) j
  chance x h := by
    let z := site i j (m - need i j (a x))
    refine (r.chance x z).trans ?_
    rw [sum_filter, sum_filter]
    apply sum_le_sum
    intro y _
    by_cases he : r.move x y = 0
    · simp [he]
    by_cases hy : a y z = true
    · have hg := (r.support x y he).further (hcol x) h hy
      simp [hg, hy]
    · simp only [ite_eq_right hy]
      split <;> simp [r.pos]

/-- The probability of even one zero after `n` pulses starting with
an occupied column. A state can include all past spin measurements. -/
theorem fills (i : ZMod m) (hcol : ∀ x, column i (a x))
    (hu : b ≤ 1)
    (p : ℕ → X → ℝ) (hp : ∀ t x, 0 ≤ p t x) (hinit : ∑ x, p 0 x = 1)
    (r : ∀ t, PulseStep a b (p t))
    (next : ∀ t y, p (t+1) y = ∑ x, (r t).move x y)
    (n : ℕ) :
    (∑ x with a x ≠ ordered m true, p n x) ≤ (m:ℝ) * ((1-b/2)^n * (2:ℝ)^m) := by
  have bound (j : ZMod m) :
      ∑ x with 0 < need i j (a x), p n x ≤ (1-b/2)^n * (2:ℝ)^m :=
    persistent _ hu p hp hinit (fun t => (r t).step i j hcol)
      (fun t => funext (next t)) m (fun x _ => need_size i j (a x)) n
  have hsum := sum_le_sum (s := univ) fun j _ => bound j
  simp only [sum_const, card_univ, ZMod.card, nsmul_eq_mul] at hsum
  refine le_trans ?_ hsum
  simp only [sum_filter]
  rw [sum_comm (f := fun j x => if 0 < need i j (a x) then p n x else 0)]
  apply sum_le_sum
  intro x _
  have hpos (j : ZMod m) (_ : j ∈ (univ : Finset (ZMod m))) :
      0 ≤ if 0 < need i j (a x) then p n x else 0 := by split <;> simp [hp]
  split
  · rename_i h
    have hx : ∃ j, 0 < need i j (a x) := by
      by_contra! he
      apply h
      funext z
      exact need_zero (i := i) (j := z.2) (Nat.eq_zero_of_le_zero (he z.2)) z.1
    obtain ⟨j,hj⟩ := hx
    simpa only [ite_eq_left hj] using single_le_sum hpos (mem_univ j)
  · exact sum_nonneg hpos

end PulseStep
end Gacs.Growth
