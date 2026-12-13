module

public import Kpz.Profile.WavePainleveSolution
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A barrier for the residual of the Painlevé approximation

The linear part absorbs a uniform equation error. The exponential
part allows for an unknown left boundary value.
-/

@[expose] public section

noncomputable section

open Real Set

namespace Kpz.Profile.Painleve

lemma exp_upper {x u : ℝ} {n : ℕ} (hx : x ≤ -(n:ℝ))
    (hu : 1 ≤ u * (2.7:ℝ)^n) : exp x ≤ u := by
  refine (exp_le_exp.mpr hx).trans ?_
  rw [exp_neg,← one_div, div_le_iff₀ (exp_pos _)]
  have hp := pow_pos (show (0:ℝ) < 2.7 by norm_num) n
  have hpos : 0 ≤ u := le_of_not_gt (fun h =>
    (lt_irrefl (1:ℝ)) (hu.trans_lt ((mul_neg_of_neg_of_pos h hp).trans zero_lt_one)))
  refine hu.trans (mul_le_mul_of_nonneg_left ?_ hpos)
  rw [← mul_one (n:ℝ),exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith only [exp_one_gt_d9]) _

def decay (s : ℝ) := 100 * exp (-2*(s+144))
def barrier (s : ℝ) := (s+145)/10^73 + decay s
def speed (s : ℝ) := 1/10^73 - 2*decay s

lemma decay_first (s : ℝ) : HasDerivAt decay (-2*decay s) s := by
  unfold decay
  convert ((((hasDerivAt_id' s).add_const (144:ℝ)).const_mul (-2)).exp.const_mul 100) using 1
  ring

lemma barrier_first (s : ℝ) : HasDerivAt barrier (speed s) s := by
  unfold barrier speed
  convert (((hasDerivAt_id' s).add_const (145:ℝ)).div_const (10^73:ℝ)).add
    (decay_first s) using 1
  ring

lemma speed_first (s : ℝ) : HasDerivAt speed (4*decay s) s := by
  unfold speed
  convert (((decay_first s).const_mul (2:ℝ)).const_sub (1/10^73:ℝ)) using 1
  ring

lemma decay_pos (s : ℝ) : 0 < decay s := by unfold decay; positivity

lemma barrier_pos {s : ℝ} (h : -144 ≤ s) : 0 < barrier s := by
  unfold barrier
  exact add_pos (div_pos (by linarith) (by norm_num)) (decay_pos _)

lemma barrier_left : 100 ≤ barrier (-144) := by
  norm_num [barrier,decay]

lemma decay_small {s : ℝ} (h : -52 ≤ s) : decay s ≤ 1/10^77 := by
  have ht : exp (-2*(s+144)) ≤ 1/10^79 :=
    exp_upper (n := 184) (by norm_num; linarith) (by norm_num)
  unfold decay
  linarith only [ht]

lemma barrier_small {s : ℝ} (h : -52 ≤ s) (ht : s ≤ 48) :
    barrier s ≤ 1/10^70 := by
  unfold barrier
  linarith only [ht,decay_small h]

lemma speed_right : 0 < speed 48 := by
  unfold speed
  linarith only [decay_small (show (-52:ℝ) ≤ 48 by norm_num)]

lemma decay_compare {k s : ℝ} (hs : -144 ≤ s)
    (hk : 4 ≤ k ∨ (-52 ≤ s ∧ 1/5 ≤ k)) :
    4*decay s + 1/10^74 < k * barrier s := by
  have hp := barrier_pos hs
  rcases hk with hk|⟨hs',hk⟩
  · apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right hk hp.le)
    unfold barrier
    linarith only [hs]
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right hk hp.le)
  unfold barrier
  linarith only [hs,decay_small hs']

end Kpz.Profile.Painleve
