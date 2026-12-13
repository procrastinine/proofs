module

public import Kpz.Profile.WaveSchurBarrier

/-!
# An elementary lower bound inside the left half of the transition
-/

@[expose] public section

noncomputable section

open Real Filter Set Finset
open scoped Topology

namespace Kpz.Profile.Schur

open Axis

namespace Mesh

variable (A : Mesh)


lemma run_le (f : ℕ → ℝ) (i m : ℕ) (c : ℝ)
    (h : ∀ j, i ≤ j → j < i+m → f (j+1)-f j ≤ c) :
    f (i+m) - f i ≤ m*c := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h₁ := ih fun j hj hk => h j hj (by omega)
    have h₂ := h (i+m) (by omega) (by omega)
    rw [Nat.cast_succ, Nat.add_succ]
    linarith only [h₁,h₂]

lemma span : ∃ m : ℕ, 1 ≤ m*A.h ∧ m*A.h ≤ 2 := by
  have hh := A.pos
  refine ⟨⌈1 / A.h⌉₊,(div_le_iff₀ hh).mp (Nat.le_ceil _),?_⟩
  have he := Nat.ceil_lt_add_one (by positivity : 0 ≤ 1/A.h)
  have hg := mul_lt_mul_of_pos_right he hh
  rw [add_mul,div_mul_cancel₀ _ hh.ne',one_mul] at hg
  linarith only [hg,A.small]

lemma left_concave {i : ℕ} (hs : A.s (i+1) ≤ -4) (hq : A.q (i+1) ≤ 1) :
    A.v (i+1) - A.v i ≤ -2 * A.h * A.q (i+1) := by
  rw [step_v,add_sub_cancel_left,div_le_iff₀ (A.gap (Nat.succ_pos i))]
  have hp := A.positive (i+1)
  calc
    _ ≤ -2 * A.h * A.q (i+1) := by
      have ht : A.s (i+1) + 2 * A.q (i+1)^2 ≤ -2 := by nlinarith only [hp,hq,hs]
      nlinarith only [mul_le_mul_of_nonneg_left ht (mul_pos A.pos hp).le]
    _ ≤ _ := by
      have hu := mul_nonpos_of_nonpos_of_nonneg
        (show -2*A.h ≤ 0 by linarith only [A.pos]) hp.le
      simpa only [mul_one] using mul_le_mul_of_nonpos_left
        (sub_le_self 1 (sq_nonneg (A.h*A.q (i+1)))) hu

/-- If q dropped below one before s = -8, concavity would force it
through zero within two intervals of length between one and two. -/
theorem lower {i : ℕ} (hi : A.s i ≤ -8) : 1 ≤ A.q i := by
  by_contra! hq
  obtain ⟨m,hm,hb⟩ := A.span
  have hc (j : ℕ) (hj : i ≤ j) (hk : j < i+m+m) :
      A.v (j+1)-A.v j ≤ -2*A.h*A.q (j+1) := by
    have hs := A.increases.monotone (show j+1 ≤ i+m+m by omega)
    rw [step_add _ (i+m) m, step_add _ i m] at hs
    exact A.left_concave (by linarith only [hs,hb,hi])
      ((A.decreases.antitone (show i ≤ j+1 by omega)).trans hq.le)
  have hh := A.pos
  have h₁ := run_le A.v i m (-2*A.h*A.q (i+m)) (fun j hj hk =>
    (hc j hj (by omega)).trans (mul_le_mul_of_nonpos_left
      (A.decreases.antitone (show j+1 ≤ i+m by omega)) (by linarith only [hh])))
  have hp := A.positive (i+m)
  have h₂ : A.v (i+m) ≤ -2*A.q (i+m) := by
    linarith only [h₁,A.nonpos i,mul_le_mul_of_nonneg_right hm hp.le]
  have h₃ : A.q (i+m+m)-A.q (i+m) ≤ m*(A.h*(-2*A.q (i+m))) := by
    apply run_le
    intro j hj hk
    have hm' := run_le A.v (i+m) (j-(i+m)) 0 (by
      intro k hk₁ hk₂
      have ht := hc k (by omega) (by omega)
      exact ht.trans (mul_nonpos_of_nonpos_of_nonneg
        (by linarith only [hh]) (A.positive (k+1)).le))
    rw [Nat.add_sub_of_le hj,mul_zero] at hm'
    rw [step_q,add_sub_cancel_left]
    exact mul_le_mul_of_nonneg_left (by linarith only [hm',h₂]) hh.le
  linarith only [h₃,A.positive (i+m+m),hp,mul_le_mul_of_nonneg_right hm hp.le]

end Mesh

end Kpz.Profile.Schur

