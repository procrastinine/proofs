module

public import Kpz.Profile.WaveSchurDiagonal

/-!
# The integer law of a rectangle

One normalization at zero suffices for every real spectral parameter.
The mean is the sum of the side lengths and the variance is the mixed
derivative of the Schur kernel. The identities are exact at finite L.
-/

@[expose] public section

noncomputable section

open Real Filter Set Finset
open scoped Topology

namespace Kpz.Profile.Schur.Axis

def mixed (a : ℕ → ℝ) (L c t : ℝ) :=
  deriv (fun u => deriv (fun l => K a L c l u) t) t

variable {b : ℝ → ℕ → ℝ} {L c : ℝ} (h : ScalarFlow b) (hL : 0 ≤ L)
    (hn : K (b L) L c 0 0 = 1) (t : ℝ)
include h hL hn

theorem mass_one : HasSum (mass (b L) L c t) 1 :=
  (constant_diagonal h hL c t).trans hn ▸ total h hL c t

lemma P_limit : Tendsto (P (b L) L c t) atTop (𝓝 1) :=
  (constant_diagonal h hL c t).trans hn ▸ cumulative_limit h hL c t

lemma P_le (n : ℕ) : P (b L) L c t n ≤ 1 := by
  rw [← cumulative h hL]
  have hs := mass_one h hL hn t
  exact (hs.summable.sum_le_tsum _ (fun i _ => mass_nonneg h hL c t i)).trans_eq hs.tsum_eq

theorem expectation :
    HasSum (fun n : ℕ => (n:ℝ) * mass (b L) L c t n) (perimeter L t) := by
  have hs := (moments h hL c t 1).hasSum
  simp only [pow_one,mean_identity h hL,constant_diagonal h hL,hn,mul_one] at hs
  exact hs

theorem second_moment :
    HasSum (fun n : ℕ => (n:ℝ)^2 * mass (b L) L c t n)
      (mixed (b L) L c t + perimeter L t^2) := by
  have hp := P_limit h hL hn t
  have hv := (hp.mul (speed_limit h hL c t))
  have hs := moment_limit h hL c t 2
  have hr := ((hp.mul hs).sub ((moment_limit h hL c t 1).pow 2)).add
    (((derivative_vanishes h hL c t).pow 2).div_const 4)
  have he := tendsto_nhds_unique hv (hr.congr (fun n => (variance h hL c t n).symm))
  simp only [one_mul,pow_one,mean_identity h hL,constant_diagonal h hL,hn,mul_one,
    zero_pow (by decide : 2 ≠ 0),zero_div,add_zero] at he
  rw [mixed,he,sub_add_cancel]
  exact (moments h hL c t 2).hasSum

theorem variance_identity :
    HasSum (fun n : ℕ => ((n:ℝ) - perimeter L t)^2 * mass (b L) L c t n)
      (mixed (b L) L c t) := by
  have hs := ((second_moment h hL hn t).sub ((expectation h hL hn t).mul_left
    (2*perimeter L t))).add ((mass_one h hL hn t).mul_left (perimeter L t^2))
  rw [show mixed (b L) L c t + perimeter L t^2 - 2*perimeter L t * perimeter L t +
    perimeter L t^2*1 = mixed (b L) L c t by ring] at hs
  convert hs using 1
  funext n
  ring

omit h hL hn in
/-- In the coordinates s = L exp(2t), u = L exp(−2t), the centring
in the variance formula is s+u. -/
lemma perimeter_eq (L t : ℝ) :
    perimeter L t = L * exp (2*t) + L * exp (-2*t) := by
  rw [neg_mul,exp_neg,two_mul,exp_add,perimeter,← sq,inv_pow]
  ring

omit h hL hn in
lemma event (a : ℕ → ℝ) (L c t : ℝ) (n : ℕ) :
    (P a L c t n:ℂ) =
      -(exp t:ℂ) * g a L c (-(exp t:ℂ)) n * j a L c (-(exp t:ℂ)) n := by
  have hs : ((-1:ℂ)^n)^2 = 1 := by rw [pow_right_comm]; simp
  rw [P,Y,(signs a L c _ n).1,(signs a L c _ n).2,
    (cast_pair _ _ _ t n).1,(cast_pair _ _ _ t n).2]
  simp only [Complex.ofReal_mul]
  linear_combination -((exp t:ℂ)*X a L c n t*V a L c n t) * hs

end Kpz.Profile.Schur.Axis
