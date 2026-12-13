module

public import Quench.Potts.Torus.SpinAxis

/-!
# Displacing one mark in the presence of two time intervals

Each momentum chord is damped by removing the same number of rows
on the two sides. The resulting spatial modulus costs the ratio of
the displacement to the number of removed rows.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.SpinTorus

open Real RowSpectrum Heat
open scoped Classical

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C]
  {n m t s k : ℕ} {l : ℝ} {P : Bulk l} (D : Calibrated C P)

def moveConstant := 4 * chordBound * exp (3/2)^2

theorem moveConstant_pos : 0 < moveConstant := by
  have := chordBound_pos
  unfold moveConstant
  positivity

local notation "X" => (Fin n → C)

include D

theorem damped_translation (S : RowSpectrum C n) (i j : X) (d : ℕ)
    (hk : 0 < k) (hn : k ≤ n) :
    S.base P i^k * S.base P j^k * ‖1-S.ratio i j ^ d‖ ≤ moveConstant * d/k := by
  have h (i j : X) := mul_le_mul (S.short_chord D i (hk.trans_le hn) hn)
    (S.short_base D j (hk.trans_le hn) hn)
    (pow_nonneg (S.base_nonneg P _) _) (by have := chordBound_pos; positivity)
  have h₁ := mul_le_mul_of_nonneg_right (h i j) (Nat.cast_nonneg (α := ℝ) d)
  have h₂ := mul_le_mul_of_nonneg_right (h j i) (Nat.cast_nonneg (α := ℝ) d)
  refine (mul_le_mul_of_nonneg_left (S.ratio_power i j d)
    (mul_nonneg (pow_nonneg (S.base_nonneg P _) _) (pow_nonneg (S.base_nonneg P _) _))).trans ?_
  rw [le_div_iff₀ (by positivity),moveConstant]
  linarith

variable [NeZero n]

theorem axis_difference (f : C → ℝ) (p : Fin n) (hk : 0 < k) (hn : k ≤ n) (t s : ℕ) :
    |axis P f n (t+k) (s+k) - spinWord (transfer C n (scale P) (bond l))
        (fun x => f (x 0)) (fun x => f (x p)) (t+k) (s+k)| ≤
      moveConstant * p.val / k * axis P f n t s := by
  obtain ⟨S,hS,_⟩ := exists_orthonormal C n (Equiv.refl C)
  rw [← norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,axis,hS.expansion D,
    hS.expansion D,axis_expansion D hS,← sum_sub_distrib,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← sum_sub_distrib,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [← mul_sub,← mul_sub,← star_sub,S.spin_site f i j p]
  change ‖((S.base P i^(s+k)*S.base P j^(t+k):ℝ):ℂ) *
      (S.spin f i j * star (S.spin f i j-S.ratio i j^p.val*S.spin f i j))‖ ≤ _
  rw [← one_sub_mul,norm_mul,Complex.norm_of_nonneg
    (mul_nonneg (pow_nonneg (S.base_nonneg P _) _) (pow_nonneg (S.base_nonneg P _) _)),
    norm_mul,norm_star,norm_mul,pow_add,pow_add]
  have h := mul_le_mul_of_nonneg_right (damped_translation D S i j p.val hk hn)
    (mul_nonneg (mul_nonneg (pow_nonneg (S.base_nonneg P i) s)
      (pow_nonneg (S.base_nonneg P j) t)) (sq_nonneg ‖S.spin f i j‖))
  convert h using 1
  ring

theorem point_difference [NeZero m] (f : C → ℝ) (i : Fin m) (p : Fin n)
    (hk : 0 < k) (hn : k ≤ n) (ht : k ≤ i.val) (hs : k ≤ m-i.val) :
    |point (scale P) (bond l) f i (0:Fin n) - point (scale P) (bond l) f i p| ≤
      moveConstant * p.val/k * axis P f n (i.val-k) (m-i.val-k) := by
  have h := axis_difference D f p hk hn (i.val-k) (m-i.val-k)
  rw [Nat.sub_add_cancel ht,Nat.sub_add_cancel hs] at h
  exact h

end Quench.Potts.SpinTorus
end
