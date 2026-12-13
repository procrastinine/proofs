module

public import Mbl.Front.Window

/-!
# The dephasing errors at all large times

The interior gap and the error in its eigenbasis give bounds uniform in every
admissible exterior. The constants here include both the commutator error
and the fourth moment bound on the largest Schmidt coefficient.
-/

@[expose] public section
noncomputable section

namespace Mbl.Front

open Filter Real
open scoped Topology

variable {r u p a c C T δ ε K : ℝ}

lemma exp_increment (hx : 0 ≤ C) (hy : C ≤ u) : u - C ≤ exp u - exp C := by
  have he := add_one_le_exp (u-C)
  have hp := exp_pos C
  have hm := mul_le_mul_of_nonneg_right he hp.le
  rw [← exp_add, sub_add_cancel] at hm
  nlinarith [mul_le_mul_of_nonneg_left (one_le_exp hx) (sub_nonneg.mpr hy)]

lemma Window.time (h : Window r (log (log T)) p a c C) (hT : 1 < T)
    (hc : 0 < c) (hC : 0 ≤ C)
    (hd : exp (-exp (C * r ^ (1 / p))) ≤ δ) :
    exp (c*r + 50) ≤ T * δ := by
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one h.one_le
  have hx : 0 ≤ C * r ^ (1/p) := by positivity
  have hle : C * r ^ (1 / p) ≤ log (log T) := by nlinarith [h.resolved]
  have ht : 0 < T := by linarith
  calc
    _ ≤ exp (exp (log (log T)) - exp (C * r ^ (1/p))) :=
      exp_le_exp.mpr ((show c*r + 50 ≤ log (log T) - C * r ^ (1/p) by
        linarith [h.resolved]).trans (exp_increment hx hle))
    _ = T * exp (-exp (C * r ^ (1/p))) := by
      rw [exp_log (log_pos hT), sub_eq_add_neg, exp_add, exp_log ht]
    _ ≤ _ := mul_le_mul_of_nonneg_left hd ht.le

lemma dephasing_error (ht : exp (c*r+50) ≤ T*δ) {x : ℝ} (hx : x ≤ 50) :
    x / (T * δ) ≤ exp (-(c*r)) := by
  have hd := (exp_pos _).trans_le ht
  apply (div_le_iff₀ hd).mpr
  calc
    x ≤ exp 50 := by linarith [add_one_le_exp 50]
    _ = exp (-(c*r)) * exp (c*r+50) := by rw [← exp_add]; ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left ht (exp_pos _).le

lemma low_entropy_error {s : ℝ} (hs : 3*s + 50 ≤ c*r) (hc : 0 ≤ c*r)
    (ht : exp (c*r+50) ≤ T*δ) (he : 0 ≤ ε) (he' : ε ≤ exp (-(c*r)))
    (hk : 0 ≤ K) (hk' : K ≤ exp (-(c*r))) :
    exp (2*s) * (8 * ((1 + 17 / (T*δ)) * K + ε^4)) ≤ exp (-s) := by
  have hsmall : exp (-(c*r)) ≤ 1 := by rw [exp_le_one_iff]; linarith
  have hde := (dephasing_error ht (x:=17) (by norm_num)).trans hsmall
  have hf : ε^4 ≤ exp (-(c*r)) :=
    (pow_le_of_le_one he (he'.trans hsmall) (by norm_num : (4:ℕ) ≠ 0)).trans he'
  have hcost : 8 * ((1 + 17 / (T*δ)) * K + ε^4) ≤ exp 50 * exp (-(c*r)) := by
    have hh : (1 + 17 / (T*δ))*K ≤ 2*K :=
      mul_le_mul_of_nonneg_right (by linarith) hk
    have h50 : 24 ≤ exp 50 := by linarith [add_one_le_exp 50]
    linarith [mul_le_mul_of_nonneg_right h50 (exp_pos (-(c*r))).le]
  refine (mul_le_mul_of_nonneg_left hcost (exp_pos _).le).trans ?_
  rw [← exp_add, ← exp_add, exp_le_exp]
  linarith

end Mbl.Front
