import Gacs.AgeCorrection

/-!
# The approximation error is proportional to the activity

Clocks that read a particular flip matter in the residual only if they
also change the current string. Their number can be controlled by a
Lyapunov function even if many spins have already changed.
-/

open Finset

noncomputable section

namespace Gacs.Readout.Model

variable {X I R : Type*} [Fintype X] [DecidableEq X] [Fintype I] [Fintype R]
  [DecidableEq I] [DecidableEq R]
  (m : Model X I R) {h r l : ℝ}

def visible (j : R) : Finset I := univ.filter fun i => j ∉ m.keep {i}

def traffic (x : X) : ℝ :=
  ∑ j, if m.write j x = x then (0:ℝ) else (m.visible j).card

omit [DecidableEq R] in
theorem price_first (hh : 0 < h) (hl : 0 < l) (i : I) (x : X) :
    mass (price h l) (m.first i x) ≤ 8*h/l := by
  apply (m.price_kick hh hl (∅,x) i).trans_eq
  simp only [toggle_empty,depth_one]
  ring

omit [DecidableEq R] in
theorem price_tangent (hh : 0 < h) (hl : 0 < l) (x : X) :
    mass (price h l) (m.tangent (atom x)) ≤ Fintype.card I * (8*h/l) := by
  rw [tangent_atom]
  apply (mass_sum (price_nn hh hl) ..).trans
  apply (sum_le_sum fun i _ => m.price_first hh hl i x).trans_eq
  rw [sum_const,card_univ,nsmul_eq_mul]

omit [DecidableEq R] in
theorem price_start (hh : 0 < h) (hl : 0 < l) (hr : 0 < r) (x : X) :
    mass (price h l) (m.dressed h r (atom x) - plain x) ≤
      4 * rate (Fintype.card I) h r / l := by
  rw [dressed,LinearMap.add_apply,LinearMap.smul_apply,include_atom,add_sub_cancel_left,
    mass_smul _ _ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (m.price_tangent hh hl x) (div_nonneg hh.le hr.le)).trans_eq
    (by unfold rate; ring)

omit [DecidableEq R] in
theorem price_transport (hh : 0 < h) (hl : 0 < l) (x : X) :
    mass (price h l) (m.tangent (jumps m.flip (atom x))) ≤
      (Fintype.card I:ℝ)^2 * (16*h/l) := by
  rw [jumps_atom,map_sum]
  apply (mass_sum (price_nn hh hl) ..).trans
  calc
    _ ≤ ∑ _ : I, (Fintype.card I * (8*h/l) + Fintype.card I * (8*h/l)) := by
      apply sum_le_sum
      intro i _
      rw [map_sub]
      exact (mass_sub (price_nn hh hl) ..).trans
        (add_le_add (m.price_tangent hh hl _) (m.price_tangent hh hl _))
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]; ring

omit [DecidableEq R] in
theorem price_pair (hh : 0 < h) (hl : 0 < l) {i j : I} (he : j ≠ i) (x : X) :
    mass (price h l) (m.pair i j x) ≤ 128*h^2/l^2 := by
  rw [pair,mass_scale,norm_neg,Complex.norm_I,one_mul]
  apply (mass_sub (price_nn hh hl) ..).trans
  apply (add_le_add (m.price_kick hh hl _ _) (m.price_kick hh hl _ _)).trans_eq
  simp [toggle_singleton he,depth,he]
  ring

omit [DecidableEq R] in
theorem price_remaining (hh : 0 < h) (hl : 0 < l) (x : X) :
    mass (price h l) (m.remaining x) ≤
      (Fintype.card I:ℝ)^2 * (128*h^2/l^2) := by
  rw [remaining]
  apply (mass_sum (price_nn hh hl) ..).trans
  calc
    _ ≤ ∑ _ : I, Fintype.card I * (128*h^2/l^2) := by
      apply sum_le_sum
      intro i _
      rw [first_field, ← same_pair,← sum_erase_eq_sub (mem_univ i)]
      apply (mass_sum (price_nn hh hl) ..).trans
      apply (sum_le_sum fun j hj => m.price_pair hh hl (mem_erase.mp hj).1 x).trans
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ _)) (by positivity)
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]; ring

omit [Fintype X] in
theorem active_eq (x : X) :
    m.activePart x =
      ∑ j, ∑ i ∈ m.visible j, (m.first i (m.write j x) - m.first i x) := by
  simp only [activePart,visible,sum_filter]
  conv => rhs; rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [show univ \ m.keep {i} = univ.filter (fun j => j ∉ m.keep {i}) by ext; simp,
    sum_filter]

theorem price_active (hh : 0 < h) (hl : 0 < l) (x : X) :
    mass (price h l) (m.activePart x) ≤ (16*h/l) * m.traffic x := by
  rw [active_eq,traffic,mul_sum]
  apply (mass_sum (price_nn hh hl) ..).trans
  apply sum_le_sum
  intro j _
  split
  · rename_i hj
    simp [hj]
  apply (mass_sum (price_nn hh hl) ..).trans
  apply (sum_le_sum fun i _ => (mass_sub (price_nn hh hl) ..).trans
    (add_le_add (m.price_first hh hl i (m.write j x)) (m.price_first hh hl i x))).trans_eq
  rw [sum_const,nsmul_eq_mul]
  ring

/-- All terms in the error that remain when no ring is active. -/
def quietCost (n : ℕ) (h r l : ℝ) :=
  rate n h r * (64 * n * h^2 / l^2 + 16 * n * h^2 / (l*r))

theorem price_error (hh : 0 < h) (hl : 0 < l) (hr : m.Reads r) (hc : m.compatible)
    (x : X) :
    mass (price h l) (m.error h r (atom x)) ≤ quietCost (Fintype.card I) h r l +
      16*h^2/(l*r) * m.traffic x := by
  have hp := hr.positive
  rw [m.error_atom h hr hc x]
  apply (mass_add (price_nn hh hl) ..).trans
  apply le_trans (add_le_add (mass_sub (price_nn hh hl) ..) le_rfl)
  rw [mass_smul _ _ (by positivity),mass_smul _ _ (by positivity),mass_smul _ _ (by positivity)]
  apply (add_le_add (add_le_add
      (mul_le_mul_of_nonneg_left (m.price_active hh hl x) (by positivity))
      (mul_le_mul_of_nonneg_left (m.price_remaining hh hl x) (by positivity)))
      (mul_le_mul_of_nonneg_left (m.price_transport hh hl x) (by positivity))).trans_eq
  unfold quietCost rate
  ring

end Gacs.Readout.Model
