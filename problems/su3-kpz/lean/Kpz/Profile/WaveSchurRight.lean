module

public import Kpz.Profile.WaveSchurLower

/-!
# An exponential bound from the discrete equation on the positive half-line
-/

@[expose] public section

noncomputable section

open Real Filter Set Finset
open scoped Topology

namespace Kpz.Profile.Schur

open Axis

namespace Mesh

variable (A : Mesh)


lemma right_convex {κ : ℝ} {i : ℕ} (hs : 2*κ^2 ≤ A.s (i+1)) :
    2*κ^2*A.h^2*A.q (i+1) ≤ A.q i + A.q (i+1+1) - 2*A.q (i+1) := by
  have hp := A.positive (i+1)
  have hi := A.recurrence (i+1)
  rw [Nat.add_sub_cancel] at hi
  apply le_of_mul_le_mul_right _ (A.gap (Nat.succ_pos i))
  rw [hi]
  have hh := A.pos
  have hv : 2*κ^2 * (1 - (A.h*A.q (i+1))^2) ≤ A.s (i+1) + 2*A.q (i+1)^2 := by
    linarith only [hs,mul_nonneg (sq_nonneg κ) (sq_nonneg (A.h*A.q (i+1))),sq_nonneg (A.q (i+1))]
  linarith only [mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ A.h^2*A.q (i+1))]

/-- A positive error in the geometric upper ratio would propagate forever,
contradicting the factorial bound at fixed length. -/
theorem ratio {κ : ℝ} (hk : 0 < κ) (hf : κ*A.h ≤ 1/2) {i : ℕ} (hi : 2*κ^2 ≤ A.s i) :
    A.q (i+1) ≤ (1-κ*A.h)*A.q i := by
  let r := 1-κ*A.h
  have hp : 0 < r := by unfold r; linarith only [hf]
  have hr : r ≤ 1 := sub_le_self _ (mul_nonneg hk.le A.pos.le)
  have hb : (1-r)^2 ≤ 2*κ^2*A.h^2*r := by
    have he : 1 ≤ 2*r := by unfold r; linarith only [hf]
    rw [show 1-r = κ*A.h by unfold r; ring]
    linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (κ*A.h))]
  let e := fun n : ℕ => A.q (n+1) - r*A.q n
  by_contra! hbad
  have he : 0 < e i := sub_pos.mpr hbad
  have h (n : ℕ) (hn : i ≤ n) : e i ≤ e n := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      have hs := hi.trans (A.increases.monotone (show i ≤ j+1 by omega))
      have hv := mul_le_mul_of_nonneg_right (A.right_convex hs) hp.le
      have hw := mul_le_mul_of_nonneg_right hb (A.positive (j+1)).le
      refine le_of_mul_le_mul_left ?_ hp
      have h₁ := mul_le_mul_of_nonneg_right hr he.le
      unfold e at ih h₁ ⊢
      linarith only [ih,h₁,hv,hw]
  have ht := (summable_pow_div_factorial (2*A.L)).tendsto_atTop_zero
  obtain ⟨m,hm,hq⟩ := ((eventually_ge_atTop i).and
    (ht.eventually_lt_const (mul_pos he A.pos))).exists
  have ha : e i ≤ A.q m := by
    have hu : e m ≤ A.q (m+1) := sub_le_self _ (mul_pos hp (A.positive m)).le
    exact (h m hm).trans (hu.trans (A.decreases (Nat.lt_succ_self _)).le)
  have hv := (le_div_iff₀ A.pos).mp ha
  exact hq.not_ge (hv.trans ((le_abs_self _).trans (Picard.flow.factorial A.length_pos.le m)))

lemma decay_step {κ : ℝ} (hk : 0 < κ) (hf : κ*A.h ≤ 1/2) {i : ℕ} (hi : 2*κ^2 ≤ A.s i) :
    A.q (i+1) * exp (κ*A.s (i+1)) ≤ A.q i * exp (κ*A.s i) := by
  have hv := add_one_le_exp (-κ*A.h)
  have hb := (A.ratio hk hf hi).trans (mul_le_mul_of_nonneg_right
    (show 1 - κ*A.h ≤ exp (-κ*A.h) by linarith only [hv]) (A.positive i).le)
  apply (mul_le_mul_of_nonneg_right hb (exp_pos _).le).trans_eq
  rw [mul_right_comm,mul_comm _ (A.q i),← exp_add, step]
  congr 2
  ring

def rightCost (κ : ℝ) := (4+(2*κ^2+1)^2)*exp (κ*(2*κ^2+1))

/-- Once the mesh resolves the chosen decay rate, the estimate is uniform in
the length. The matching point depends only on that rate. -/
theorem right_bound {κ : ℝ} (hk : 0 < κ) (hf : κ*A.h ≤ 1/2) {i : ℕ} (hi : 0 ≤ A.s i) :
    A.q i * exp (κ*A.s i) ≤ rightCost κ := by
  induction i with
  | zero =>
    rw [s_zero] at hi
    have hh := A.pos
    exact ((div_neg_of_neg_of_pos (by norm_num) (pow_pos hh 2)).not_ge hi).elim
  | succ i ih =>
    by_cases hs : 2*κ^2 ≤ A.s i
    · exact (A.decay_step hk hf hs).trans (ih (by linarith only [hs,sq_nonneg κ]))
    have hb : A.s (i+1) ≤ 2*κ^2+1 := by rw [step]; linarith only [hs,A.small]
    unfold rightCost
    exact mul_le_mul ((A.upper (i+1)).trans
      (by linarith only [pow_le_pow_left₀ hi hb 2]))
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb hk.le)) (exp_pos _).le (by positivity)

end Mesh

end Kpz.Profile.Schur
