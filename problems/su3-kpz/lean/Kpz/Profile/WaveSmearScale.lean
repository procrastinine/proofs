module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# Balancing the distance to fusion with the rapidity separation

If a negative power of the separation is lost away from the diagonal,
a smaller polynomial distance to the boundary compensates for it.
-/

@[expose] public section
noncomputable section
open Real
namespace Kpz.Profile.Cut.Smear

variable {η s M C K c D t y : ℝ} {m : ℕ}

theorem scale_small (hη : 0 < η) (hη' : η ≤ 1)
    (h : 1-t ≤ η^(2*(m+1)+2)) (hty : t ≤ y) (hy : y ≤ 1) :
    (1/η^2)^m * |t-y| ≤ η^2 := by
  have hb : |t-y| ≤ (η^2)^m * η^2 := by
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hty),← pow_mul,← pow_add]
    exact (show y-t ≤ 1-t by linarith).trans
      (h.trans (pow_le_pow_of_le_one hη.le hη' (by omega)))
  exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (1/η^2)^m)).trans_eq
    (by rw [one_div,inv_pow,inv_mul_cancel_left₀ (by positivity)])

theorem sep_bound (hC : 1 ≤ C) (hK : 1 ≤ K) (hs : 1 ≤ s)
    (hη : 0 < η) (hη' : η ≤ 1)
    (h : 1-t ≤ η^(2*(m+1)+2)) (hty : t ≤ y) (hy : y ≤ 1) :
    C * s^m * (1/η^2)^m * |t-y| ≤ ((C+K)*s^(m+1))^2 * η^2 := by
  have hc : 0 < C := by linarith
  have hk : 0 < K := by linarith
  have hs' : 0 < s := by linarith
  have hb : 1 ≤ (C+K)*s^(m+1) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hs)
  rw [mul_assoc (C*s^m)]
  refine mul_le_mul ?_ (scale_small hη hη' h hty hy) (by positivity) (sq_nonneg _)
  refine le_trans ?_ (le_self_pow₀ hb (by decide : 2 ≠ 0))
  gcongr
  · linarith
  · exact Nat.le_succ _

theorem scale_final (hC : 1 ≤ C) (hK : 1 ≤ K) (hs : 1 ≤ s) (hM : 1 ≤ M)
    (hc : 0 < c) (hη : 0 < η) :
    D^2 * (16*π*(6*((C+K)*s^(m+1))^2*η)/(c/(s+M)^2)) ≤
      (1+96*π*(C+K)^2/c) * D^2 * (s+M)^(2*(m+1)+2) * η := by
  have ht : 0 < s + M := by linarith
  have hs' : 0 < s := by linarith
  calc
    _ = (96*π*(C+K)^2/c) * D^2 * s^(2*(m+1)) * (s+M)^2 * η := by
      rw [mul_pow,← pow_mul,Nat.mul_comm (m+1)]
      field_simp
      ring
    _ ≤ (1+96*π*(C+K)^2/c) * D^2 * (s+M)^(2*(m+1)) * (s+M)^2 * η := by
      gcongr <;> linarith
    _ = _ := by rw [pow_add]; ring

end Kpz.Profile.Cut.Smear
