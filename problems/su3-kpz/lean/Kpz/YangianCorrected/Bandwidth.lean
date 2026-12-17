import Kpz.YangianCorrected.Fusion
import Mathlib.Tactic.NoncommRing

/-!
# A Casimir bound for interchanging two registers

If a matrix commutes with the sum of register spin and physical spin,
each block between two register-spin sectors enjoys the same symmetry.
Consequently the two Casimir eigenvalues of a nonzero block can differ
by at most a fixed multiple of the register width. The bound is useful
at complex rapidities, where the norm of the full interchange itself
can be exponentially large.
-/

noncomputable section
namespace Kpz.Yangian.Corrected
namespace Doublet
open Finset

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {I J : Type*}
  [Fintype I] [Fintype J]

def casimir (T : I → A) := ∑ i, T i * T i

omit [NormedAlgebra ℂ A] in
theorem casimir_bound {T Q : I → A} {Y : A} (h : ∀ i, Commute (T i + Q i) Y) :
    ‖casimir T * Y - Y * casimir T‖ ≤ (4 * ∑ i, ‖T i‖ * ‖Q i‖) * ‖Y‖ := by
  rw [casimir,sum_mul,mul_sum,← sum_sub_distrib,mul_sum,sum_mul]
  refine (norm_sum_le ..).trans (sum_le_sum fun i _ => ?_)
  have he : T i * Y - Y * T i = Y * Q i - Q i * Y := by
    have he := (h i).eq
    rw [add_mul,mul_add] at he
    exact sub_eq_sub_iff_add_eq_add.mpr (he.trans (add_comm ..))
  have hb : ‖T i * Y - Y * T i‖ ≤ 2 * ‖Q i‖ * ‖Y‖ := by
    rw [he]
    refine (norm_sub_le ..).trans ((add_le_add (norm_mul_le ..)
      (norm_mul_le ..)).trans_eq ?_)
    ring
  rw [show T i * T i * Y - Y * (T i * T i) =
    T i * (T i * Y - Y * T i) + (T i * Y - Y * T i) * T i by noncomm_ring]
  refine (norm_add_le ..).trans ((add_le_add ((norm_mul_le ..).trans
      (mul_le_mul_of_nonneg_left hb (norm_nonneg _))) ((norm_mul_le ..).trans
      (mul_le_mul_of_nonneg_right hb (norm_nonneg _)))).trans_eq ?_)
  ring

variable {T Q : I → A} {P : J → A} {C : J → ℝ} {X : A}

omit [Fintype J] in
theorem casimir_difference (hr : ∀ i, casimir T * P i = (C i : ℂ) • P i)
    (hl : ∀ i, P i * casimir T = (C i : ℂ) • P i)
    (hp : ∀ i a, Commute (T a + Q a) (P i))
    (hx : ∀ a, Commute (T a + Q a) X)
    (i j : J) (h : P i * X * P j ≠ 0) :
    |C i - C j| ≤ 4 * ∑ a, ‖T a‖ * ‖Q a‖ := by
  have hb := casimir_bound (T:=T) (Q:=Q) (Y:=P i * X * P j)
    (fun a => ((hp i a).mul_right (hx a)).mul_right (hp j a))
  rw [← mul_assoc,← mul_assoc,hr,mul_assoc (P i * X),hl,
    smul_mul_assoc,smul_mul_assoc,mul_smul_comm,← sub_smul,norm_smul,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hb
  exact le_of_mul_le_mul_right hb (norm_pos_iff.mpr h)

theorem conjugation_bound (hr : ∀ i, casimir T * P i = (C i : ℂ) • P i)
    (hl : ∀ i, P i * casimir T = (C i : ℂ) • P i)
    (hp : ∀ i a, Commute (T a + Q a) (P i))
    (hn : ∀ i, ‖P i‖ ≤ 1)
    (hx : ∀ a, Commute (T a + Q a) X)
    {z w : J → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hz : ∀ i j, ‖z i * w j‖ ≤ Real.exp (B * |C i - C j|)) :
    ‖(∑ i, z i • P i) * X * (∑ j, w j • P j)‖ ≤
      (Fintype.card J : ℝ)^2 * Real.exp (B * (4 * ∑ a, ‖T a‖ * ‖Q a‖)) * ‖X‖ := by
  let R := Real.exp (B * (4 * ∑ a, ‖T a‖ * ‖Q a‖))
  rw [sum_mul,sum_mul]
  refine (norm_sum_le ..).trans (le_trans
    (b:=∑ _i : J, ∑ _j : J, R * ‖X‖) (sum_le_sum fun i _ => ?_) ?_)
  · rw [mul_sum]
    apply (norm_sum_le ..).trans
    refine sum_le_sum fun j _ => ?_
    rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,smul_smul]
    by_cases he : P i * X * P j = 0
    · rw [he,smul_zero,norm_zero]
      unfold R
      positivity
    have hw := casimir_difference hr hl hp hx i j he
    have hw' : ‖z i * w j‖ ≤ R := (hz i j).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hw hB))
    rw [mul_comm (w j),norm_smul]
    refine mul_le_mul hw' ?_ (norm_nonneg _) (Real.exp_pos _).le
    exact (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _) (hn j)).trans
      ((norm_mul_le ..).trans (mul_le_of_le_one_left (norm_nonneg _) (hn i))))
  · simp only [sum_const,card_univ,nsmul_eq_mul,R]
    exact le_of_eq (by ring)

end Doublet
end Kpz.Yangian.Corrected
