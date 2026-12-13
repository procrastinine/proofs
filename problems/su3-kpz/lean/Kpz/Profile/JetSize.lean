import Kpz.Profile.JetGraph

/-!
# Integrating a quadratic phase error

A row of width s can have an error proportional to (s + |u|)².
The incoming Green coefficients convert this into a cost of order s
for momentum, and a bounded cost for frequency. The constants depend
on the rank and are uniform in the width.
-/
noncomputable section

open Real Filter Set MeasureTheory

namespace Kpz.Profile.Cut.Jet
open Scatter.Cell

variable {d : ℕ}


def scaleBound (d : ℕ) := 65536 * (2+(d:ℝ))^2

lemma scaleBound_pos (d : ℕ) : 0 < scaleBound d := by
  unfold scaleBound
  positivity

lemma kernel_at (a : Plane d) (j : Fin 2) (n m : ℕ) (u : ℝ)
    (hl : n ≤ m+1) (hr : m ≤ n+1) :
    |adjoint j a m u| * ((n:ℝ)+1+|u|)^2 ≤
      scaleBound d * factor j (n+1) * ((n:ℝ)+1) * (1/((n:ℝ)+1+|u|)^2) := by
  let s := (n:ℝ)+1
  let v := (m:ℝ)+1
  let x := v+|u|
  let y := s+|u|
  let z := (v+d-height a)*(v+height a)/(2*π*d)
  have hs : 1 ≤ s := by dsimp [s]; simp
  have hv : 1 ≤ v := by dsimp [v]; simp
  have hx : 0 < x := by dsimp [x]; linarith [abs_nonneg u]
  have hy : 0 < y := by dsimp [y]; linarith [abs_nonneg u]
  have hv' : s ≤ v+1 := by unfold s v; exact_mod_cast Nat.succ_le_succ hl
  have hs' : v ≤ s+1 := by unfold s v; exact_mod_cast Nat.succ_le_succ hr
  have hxy : y ≤ 2*x := by unfold x y; linarith [abs_nonneg u]
  have h1 : 1 ≤ (height a:ℝ) := by exact_mod_cast height_pos a
  have h2 : (height a:ℝ) < d := by exact_mod_cast height_lt a
  have h3 : 1 ≤ 2*π*d := by
    nlinarith [Real.pi_gt_three, mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le)
      (show 0 ≤ (d:ℝ)-1 by linarith)]
  have hz : |z| ≤ (2+(d:ℝ))^2 * s^2 := by
    have ha : 0 ≤ v+d-height a := by linarith
    have hb : 0 ≤ v+height a := by linarith
    have hc : 0 ≤ (d:ℝ)*(s-1) := mul_nonneg (by positivity) (by linarith)
    have h4 : 0 < 2*π*d := by linarith
    unfold z
    rw [abs_of_nonneg (by positivity)]
    refine (div_le_self (mul_nonneg ha hb) h3).trans ?_
    rw [← mul_pow, sq]
    exact mul_le_mul (by linarith) (by linarith) hb (by linarith)
  have h0 : |adjoint j a m u| ≤ 2048 * |z| / x ^ (4+j.val) :=
    rational_bound j z hx (by dsimp [x]; linarith)
      (denom_lower (s := v) (by linarith) (by linarith) _)
      (denom_lower (s := v) (by linarith) (by linarith) _)
  have hy4 : y^4 ≤ 16*x^4 := by convert pow_le_pow_left₀ hy.le hxy 4 using 1; ring
  have hs0 : 0 < s := by linarith
  have h5 : s ≤ 2*x := by dsimp [x]; linarith [abs_nonneg u]
  change |adjoint j a m u| * y^2 ≤ scaleBound d * factor j s * s * (1/y^2)
  calc
    _ ≤ (2048 * ((2+(d:ℝ))^2 * s^2) / x^(4+j.val)) * y^2 := by
      refine mul_le_mul_of_nonneg_right (h0.trans ?_) (sq_nonneg _)
      gcongr
    _ ≤ _ := by
      fin_cases j
      · norm_num [scaleBound,factor]
        field_simp
        linarith [pow_pos hx 4]
      · norm_num [scaleBound,factor]
        field_simp
        linarith [mul_le_mul h5 hy4 (by positivity) (by positivity)]

def boundAt (d : ℕ) (j : Fin 2) (n : ℕ) (u : ℝ) :=
  scaleBound d * factor j (n+1) * ((n:ℝ)+1) * (1/((n:ℝ)+1+|u|)^2)

lemma boundAt_nonneg (d : ℕ) (j : Fin 2) (n : ℕ) (u : ℝ) :
    0 ≤ boundAt d j n u := by
  have h := scaleBound_pos d
  have hf : 0 ≤ factor j ((n:ℝ)+1) := factor_pos _ (by positivity)
  unfold boundAt
  positivity

theorem inward_bound (a : Plane d) (j : Fin 2) (n : ℕ) (u : ℝ) :
    |inward j a n u| * ((n:ℝ)+1+|u|)^2 ≤ (2+d) * boundAt d j n u := by
  let c := boundAt d j n u
  let x := ((n:ℝ)+1+|u|)^2
  have hx : 0 ≤ x := sq_nonneg _
  have hc : 0 ≤ c := boundAt_nonneg _ _ _ _
  have hl (m : ℕ) (hm : n ≤ m+1) (hm' : m ≤ n+1) :
      |lateral a m * adjoint j a m u| * x ≤ c := by
    rw [abs_mul, abs_of_pos (lateral_mem a m).1, mul_assoc]
    exact (mul_le_of_le_one_left (by positivity) (lateral_mem a m).2).trans
      (kernel_at a j n m u hm hm')
  have hp : |previous (fun m => lateral a m * adjoint j a m u) n| * x ≤ c := by
    cases n with
    | zero => simpa only [previous,abs_zero,zero_mul] using hc
    | succ n => exact hl n (by omega) (by omega)
  have hv : |∑ b : Plane d, vertical b a n * adjoint j b n u| * x ≤ (d:ℝ)*c := by
    refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hx).trans ?_
    rw [Finset.sum_mul]
    refine (Finset.sum_le_sum (g := fun _ => c) fun b _ => ?_).trans ?_
    · rw [abs_mul,abs_of_nonneg (vertical_mem b a n).1,mul_assoc]
      exact (mul_le_of_le_one_left (by positivity) (vertical_mem b a n).2).trans
        (kernel_at b j n n u (by omega) (by omega))
    · rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      gcongr
      omega
  unfold inward
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) hx).trans ?_
  rw [add_mul]
  refine (add_le_add ?_ hv).trans_eq (show c + c + (d:ℝ)*c = (2+d)*c by ring)
  refine (mul_le_mul_of_nonneg_right (abs_add_le _ _) hx).trans ?_
  rw [add_mul]
  exact add_le_add (hl _ (by omega) le_rfl) hp

def sumBound (d : ℕ) := (2+(d:ℝ)) * scaleBound d * π

lemma sumBound_nonneg (d : ℕ) : 0 ≤ sumBound d := by
  have h := scaleBound_pos d
  unfold sumBound
  positivity

theorem against_error (a : Plane d) (j : Fin 2) (n : ℕ) {E : ℝ} (he : 0 ≤ E)
    {f : ℝ → ℝ} (hf : ∀ u : ℝ, |f u| ≤ E*((n:ℝ)+1+|u|)^2) :
    |∫ u, inward j a n u * f u| ≤ sumBound d * E * factor j (n+1) := by
  have hf0 : 0 ≤ factor j ((n:ℝ)+1) := factor_pos _ (by positivity)
  have hb := scaleBound_pos d
  have hx : 0 < (n:ℝ)+1 := by positivity
  have hc := cauchy_kernel hx
  let c := (2+(d:ℝ)) * scaleBound d * E * factor j (n+1) * ((n:ℝ)+1)
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hc.1.const_mul c) (Filter.Eventually.of_forall fun u => ?_)).trans ?_
  swap
  · rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hc.2 hc0).trans_eq (by
      dsimp [sumBound,c]
      field_simp)
  · rw [Real.norm_eq_abs, abs_mul]
    refine (mul_le_mul_of_nonneg_left (hf u) (abs_nonneg _)).trans ?_
    rw [mul_left_comm]
    refine (mul_le_mul_of_nonneg_left (inward_bound a j n u) he).trans_eq ?_
    unfold boundAt c
    ring

end Kpz.Profile.Cut.Jet
