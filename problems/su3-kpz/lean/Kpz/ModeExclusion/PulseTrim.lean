import Kpz.ModeExclusion.PulseRamp
import Kpz.ModeExclusion.MarkPulse

/-!
# Shifting and averaging a scalar interval

Orthogonality of the scalar increments bounds every translation error by
the square root of the number of sites lost at one edge, with the same
constant as for the interval itself.
-/
noncomputable section

open Matrix Finset Filter Topology Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Fibre Kpz.Setting
open scoped InnerProductSpace ComplexConjugate

namespace Kpz.ModeExclusion.Microscopic

variable {d : ℕ} [NeZero d] {q r : Matrix (Fin d) (Fin d) ℂ} {x y : ℤ} {v w : Hs d}
open Kpz.LaxFamily Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter Kpz.Profile.Optical

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {n a s : ℕ}
  {S : Kpz.LaxFamily.Setting n d} (hS : IsDefiningSU S)
  (R : RectangleModule ι d a s) (ha₁ : 1 ≤ a) (ha : a < d)


lemma shift_letter (b x : ℤ) (a : Lt d) (v : Hs d) :
    Sh b (writeLetter x a v) = writeLetter (x+b) a (Sh b v) := by
  refine ext_coef fun w => ?_
  change v (shW (-b) w - Finsupp.single x a) =
    v (shW (-b) (w - Finsupp.single (x+b) a))
  apply congrArg v
  suffices h : shW (-b) (w - Finsupp.single (x+b) a) =
      shW (-b) w - shW (-b) (Finsupp.single (x+b) a) by
    rw [h,shW_single,add_neg_cancel_right]
  exact Finsupp.ext fun z => by simp only [shW_apply,Finsupp.sub_apply]

lemma shift_fresh (b x : ℤ) (q : Matrix (Fin d) (Fin d) ℂ) (v : Hs d) :
    Sh b (fresh q x v) = fresh q (x+b) (Sh b v) := by
  simp only [fresh,map_sum,map_smul,shift_letter]
  refine sum_congr rfl fun j _ => ?_
  rw [←Sh_qv,Sh_apply,shW_single,add_neg_cancel_right]

lemma shift_past (q : Matrix (Fin d) (Fin d) ℂ) (u : ℝ) (b x : ℤ) :
    Sh b (past hS R ha₁ ha q u x) = past hS R ha₁ ha q u (x+b) := by
  rw [past,past,bn_translate,Sh_add,show b+(x-1) = x+b-1 by omega,←bn_translate]

lemma shift_increment (u : ℝ) (b x : ℤ) :
    Sh b (increment hS R ha₁ ha u x) = increment hS R ha₁ ha u (x+b) := by
  simp only [increment,numerator,map_smul,map_sum,shift_fresh,shift_past]

lemma mark_add (u : ℝ) (b L : ℕ) :
    mark hS R ha₁ ha u (b+L) = mark hS R ha₁ ha u b + Sh b (mark hS R ha₁ ha u L) := by
  rw [mark,mark,mark,sum_range_add,map_sum]
  simp only [shift_increment,Nat.cast_add,add_comm (b:ℤ)]

lemma mark_shift (u : ℝ) (b L : ℕ) :
    ‖Sh b (mark hS R ha₁ ha u L) - mark hS R ha₁ ha u L‖ ≤
      2 * ‖mark hS R ha₁ ha u b‖ := by
  have h : Sh b (mark hS R ha₁ ha u L) - mark hS R ha₁ ha u L =
      Sh L (mark hS R ha₁ ha u b) - mark hS R ha₁ ha u b := by
    rw [sub_eq_sub_iff_add_eq_add,add_comm,←mark_add,add_comm (Sh _ _),←mark_add,Nat.add_comm]
  rw [h]
  simpa [two_mul] using norm_sub_le (Sh L (mark hS R ha₁ ha u b)) (mark hS R ha₁ ha u b)

lemma mark_small (u : ℝ) {b L : ℕ} {r : ℝ} (hr : 0 ≤ r) (hb : (b:ℝ) ≤ r^2*L) :
    ‖mark hS R ha₁ ha u b‖ ≤ r*‖mark hS R ha₁ ha u L‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mark_norm,mark_norm,←mul_assoc]
  exact mul_le_mul_of_nonneg_right hb (by rw [←increment_norm hS R ha₁ ha u 0];positivity)

end Kpz.ModeExclusion.Microscopic

namespace Kpz.ModeExclusion.Quantum

open Microscopic Kpz.LaxFamily Real Kpz.Profile Kpz.Profile.Scatter

lemma cutMean_close {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m : ℕ} {f : ℕ → E} {D : ℝ} {x : E}
    (hm : 1 ≤ m) (hf : ∀ i < m, ‖f i - x‖ ≤ D) : ‖cutMean m f - x‖ ≤ D := by
  have h := cutMean_bound (le_trans (norm_nonneg _) (hf 0 hm)) hf
  rw [cutMean_sub,cutMean_const hm] at h
  exact h

variable {d : ℕ} [NeZero d] {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {n a s : ℕ} {S : Kpz.LaxFamily.Setting n d} (hS : IsDefiningSU S)
  (R : RectangleModule ι d a s) (ha₁ : 1 ≤ a) (ha : a < d)

lemma ramp_close {k m L : ℕ} {r : ℝ} (hk : 1 ≤ k) (hm : k ≤ m)
    (hr : 0 ≤ r) (he : 2*(m:ℝ) ≤ r^2*L) :
    ‖(2:ℂ) • ramp hS R ha₁ ha k m L - mark hS R ha₁ ha 0 L‖ ≤
      2*r*‖mark hS R ha₁ ha 0 L‖ := by
  rw [ramp,smul_inv_smul₀ (by norm_num : (2:ℂ) ≠ 0)]
  refine cutMean_close (hk.trans hm) (f:=fun i => Sh i (spread k _)) ?_
  intro i hi
  rw [spread,map_cutMean]
  refine cutMean_close hk ?_
  intro j hj
  rw [Sh_add,Sh_add,show (i:ℤ)+j+1 = ↑(i+j+1:ℕ) by omega,mul_assoc]
  refine (mark_shift hS R ha₁ ha 0 _ _).trans
    (mul_le_mul_of_nonneg_left (mark_small hS R ha₁ ha 0 hr ?_) (by norm_num))
  exact le_trans (by exact_mod_cast (show i+j+1 ≤ 2*m by omega)) he

end Kpz.ModeExclusion.Quantum
