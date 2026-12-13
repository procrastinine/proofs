module

public import Quench.Three.Contact.Profile

/-!
# Low spatial frequencies supply a fixed part of the profile

Energy exceeds absolute momentum by the spin dimension for every
nonzero vacuum matrix element. A difference of positive-time
transforms detects just the part whose wavelength is large compared
to the block. This gives a lower bound with the same power as the
upper bound, uniformly in the block fraction.
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Three.Magnetic

open Real Modular

variable {w : ℕ → Weights} {u A s z : ℝ}

theorem profile_improvement (hs : 0 < s) :
    exp (-(2/15)*s-2) * axisProfile s ≤ axisProfile (2*s)/2 := by
  have hh : exp (-2) ≤ 1/4 := by
    rw [exp_neg,one_div]
    refine inv_anti₀ (by norm_num) ?_
    rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
    nlinarith [add_one_le_exp (1:ℝ)]
  rw [sub_eq_add_neg,exp_add,mul_right_comm]
  have hp := mul_le_mul_of_nonneg_right (profile_double hs) (exp_pos (-2)).le
  exact hp.trans ((mul_le_mul_of_nonneg_left hh
    (mul_nonneg zero_le_two (profile_pos (by positivity)).le)).trans_eq (by ring))

theorem Control.angular_cut (h : Control w u) {a : Label} (hz : 0 < z)
    (hh : 0 < timeTerm (w 0) (2*(8*π*z)) a -
      exp (-(2/15)*(8*π*z)-2) * timeTerm (w 0) (8*π*z) a) :
    ¬a.Neutral ∧ z * |a.momentum| < 1/2 := by
  have hn : ¬ a.Neutral := by
    intro ha
    simp [timeTerm,h.neutral a ha] at hh
  refine ⟨hn,?_⟩
  by_contra! h₀
  rw [Label.momentum,abs_mul,abs_of_pos (show (0:ℝ) < 2*π by positivity)] at h₀
  have hc := mul_le_mul_of_nonneg_left (charged_cone hn) (show 0 ≤ 8*π*z by positivity)
  have he : -(2*(8*π*z)) * energy a ≤ -(2/15)*(8*π*z)-2 + -(8*π*z) * energy a := by
    linarith
  rw [sub_pos,timeTerm,timeTerm,mul_left_comm _ (w 0 _),← exp_add] at hh
  exact hh.not_ge (mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (h.nonneg _ _))

theorem Control.low_modes (h : Control w u) (hp : HasProfile (w 0) A)
    (hA : 0 < A) (hz : z ∈ Set.Ioc (0:ℝ) 1) :
    ∃ F : Finset Label, (∀ a ∈ F, ¬a.Neutral ∧ z * |a.momentum| < 1/2) ∧
      lowScale/4*A*z^(-(4/15:ℝ)) < ∑ a ∈ F, timeTerm (w 0) (2*(8*π*z)) a := by
  let s := 8*π*z
  have hz₀ := hz.1
  have hs : 0 < s := by unfold s; positivity
  let c := exp (-(2/15)*s-2)
  have hc : 0 < c := exp_pos _
  let g (a : Label) := timeTerm (w 0) (2*s) a - c * timeTerm (w 0) s a
  have hg : HasSum g (A*axisProfile (2*s) - c*(A*axisProfile s)) :=
    (hp _ (by positivity)).sub ((hp s hs).mul_left c)
  have ht : lowScale/4*A*z^(-(4/15:ℝ)) < A*axisProfile (2*s)-c*(A*axisProfile s) := by
    have hm : lowScale*z^(-(4/15:ℝ)) ≤ axisProfile (2*s) := profile_scale hz
    have hi : c*axisProfile s ≤ axisProfile (2*s)/2 := profile_improvement hs
    have h₁ := mul_le_mul_of_nonneg_left hm hA.le
    have h₂ := mul_le_mul_of_nonneg_left hi hA.le
    linarith [mul_pos hA (profile_pos (show 0 < 2*s by positivity))]
  obtain ⟨F,hF⟩ := (hg.eventually (lt_mem_nhds ht)).exists
  refine ⟨F.filter (fun a => 0 < g a),fun a ha => h.angular_cut hz₀ (mem_filter.mp ha).2,
    hF.trans_le ?_⟩
  rw [sum_filter]
  refine sum_le_sum fun a _ => ?_
  split
  · exact sub_le_self _ (mul_nonneg hc.le (mul_nonneg (h.nonneg _ _) (exp_pos _).le))
  exact le_of_not_gt (by assumption)

end Quench.Potts.Three.Magnetic
end
