module

public import Kpz.Profile.WaveSchurRight

/-!
# Local bounds on first and second differences
-/

@[expose] public section

noncomputable section

open Real Filter Set Finset
open scoped Topology

namespace Kpz.Profile.Schur

open Axis

namespace Mesh

variable (A : Mesh)


def cost (R : ℝ) := 2*(R*roof R + 2*(roof R)^3)

lemma roof_pos (R : ℝ) : 0 < roof R := by unfold roof; positivity

lemma cost_pos {R : ℝ} (hr : 0 ≤ R) : 0 < cost R := by unfold cost roof; positivity

lemma q_bound {R : ℝ} {i : ℕ} (hi : |A.s i| ≤ R) : A.q i ≤ roof R :=
  (A.upper i).trans (by unfold roof; nlinarith [sq_abs (A.s i),abs_nonneg (A.s i)])

lemma accel {R : ℝ} {i : ℕ} (hi : |A.s (i+1)| ≤ R) (he : A.h*roof R ≤ 1/2) :
    |(A.v (i+1) - A.v i)/A.h| ≤ cost R := by
  have hh := A.pos
  have hp := A.positive (i+1)
  have hr := (abs_nonneg _).trans hi
  have hq := A.q_bound hi
  have hb := roof_pos R
  have hd : 1/2 ≤ 1 - (A.h*A.q (i+1))^2 := by
    have hx := (mul_le_mul_of_nonneg_left hq hh.le).trans he
    nlinarith only [hx,mul_pos hh hp]
  rw [step_v,add_sub_cancel_left,div_right_comm,mul_div_cancel_left₀ _ hh.ne',
    abs_div,abs_of_pos (A.gap (Nat.succ_pos i)),div_le_iff₀ (A.gap (Nat.succ_pos i))]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos hp,abs_of_pos (by positivity : 0 < 2*A.q (i+1)^3)]
  have h₁ := mul_le_mul hi hq hp.le hr
  have h₂ := pow_le_pow_left₀ hp.le hq 3
  have h₃ := mul_le_mul_of_nonneg_left hd (cost_pos hr).le
  unfold cost at h₃ ⊢
  linarith only [h₁,h₂,h₃]

lemma slope_bound {R : ℝ} {i : ℕ} (hi : |A.s i|+2 ≤ R) (he : A.h*roof R ≤ 1/2) :
    |A.v i| ≤ roof R + 2*cost R := by
  obtain ⟨m,hm,hb⟩ := A.span
  have hh := A.pos
  have hr : 0 ≤ R := by linarith only [hi,abs_nonneg (A.s i)]
  have hc := cost_pos hr
  have h₁ (j : ℕ) (hj : i ≤ j) (hk : j < i+m) :
      A.v (j+1) - A.v j ≤ A.h*cost R := by
    have hs := A.increases.monotone (show j+1 ≤ i+m by omega)
    rw [step_add _ i m] at hs
    have ht := A.increases.monotone (show i ≤ j+1 by omega)
    have hg : |A.s (j+1)| ≤ R := by
      rw [abs_le]
      constructor <;> linarith only [hs,ht,hi,hb,le_abs_self (A.s i),neg_le_abs (A.s i)]
    rw [mul_comm,← div_le_iff₀ hh]
    exact (le_abs_self _).trans (A.accel hg he)
  have h₂ : A.q (i+m) - A.q i ≤ m*(A.h*(A.v i + 2*cost R)) := by
    apply run_le
    intro j hj hk
    have hv := run_le A.v i (j-i) (A.h*cost R) (fun k hk₁ hk₂ =>
      h₁ k hk₁ (by omega))
    rw [Nat.add_sub_of_le hj] at hv
    have ha : ((j-i:ℕ):ℝ)*A.h ≤ 2 :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (show j-i ≤ m by omega)) hh.le).trans hb
    rw [step_q,add_sub_cancel_left]
    apply mul_le_mul_of_nonneg_left _ hh.le
    linarith only [hv,mul_le_mul_of_nonneg_right ha hc.le]
  rw [abs_of_nonpos (A.nonpos i)]
  have hu := A.q_bound (show |A.s i| ≤ R by linarith only [hi])
  have hl : (m:ℝ)*A.h*(A.v i + (roof R + 2*cost R)) ≥ 0 := by
    linarith only [hu,h₂,A.positive (i+m),mul_le_mul_of_nonneg_right hm (roof_pos R).le]
  rw [add_comm (A.v i)] at hl
  exact neg_le_iff_add_nonneg.mpr (nonneg_of_mul_nonneg_right hl (zero_lt_one.trans_le hm))

end Mesh

end Kpz.Profile.Schur

