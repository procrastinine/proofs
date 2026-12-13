module

public import Quench.Potts.Pressure.PressureSides
public import Quench.Potts.Pressure.PressureDescent

/-!
# The middle line can be approached from points with a smaller modulus
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Potts.Pressure

open Real Matrix Inversion

variable {C : Type*} [Fintype C] [DecidableEq C] [Nonempty C] {n : ℕ} {l ε : ℝ}
  {P : Bulk l} (Ω : Vacuum (finRotate n) C) {z w : ℂ}

variable {δ T : ℝ}

open Metric

def core (δ T : ℝ) := HarmonicBox.box 0 (1/2-δ) (-T) T

theorem in_region (hd : 0 < δ) (hz : z ∈ core δ T) : z ∈ region δ T :=
  ⟨hz.1,by linarith [hz.2.1],by linarith [hz.2.2.1],by linarith [hz.2.2.2]⟩

theorem disc_maps (hd : 0 < δ) (hd' : δ < 1/4) (hw : w ∈ segment T)
    (hz : z ∈ closedBall (0:ℂ) 2) :
    w + δ*z ∈ closedBall w (2*δ) ∧ w + δ*z ∈ band := by
  have hh : ‖(δ:ℂ)*z‖ ≤ 2*δ := by
    rw [norm_mul,Complex.norm_of_nonneg hd.le,mul_comm]
    rw [mem_closedBall,dist_zero_right] at hz
    exact mul_le_mul_of_nonneg_right hz hd.le
  refine ⟨by rwa [mem_closedBall,dist_eq_norm,add_sub_cancel_left],?_⟩
  have h := abs_le.mp ((Complex.abs_re_le_norm _).trans hh)
  rw [band,Set.mem_preimage,Set.mem_Icc,Complex.add_re,segment_re hw]
  constructor <;> linarith

theorem inner_maps (hd : 0 < δ) (hd' : δ < 1/4) (hw : w ∈ segment T)
    (hz : z ∈ ball (-1:ℂ) (1/2)) : w + δ*z ∈ region δ T := by
  rw [mem_ball,dist_eq_norm,sub_neg_eq_add] at hz
  have hh : ‖(δ:ℂ)*(z+1)‖ < δ/2 := by
    rw [norm_mul,Complex.norm_of_nonneg hd.le]
    linarith [mul_lt_mul_of_pos_left hz hd]
  have hr := abs_lt.mp ((Complex.abs_re_le_norm _).trans_lt hh)
  have hi := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt hh)
  rw [mul_add,mul_one,Complex.add_re,Complex.ofReal_re] at hr
  rw [mul_add,mul_one,Complex.add_im,Complex.ofReal_im] at hi
  simpa only [region,HarmonicBox.box,Set.mem_ofPred_eq,Complex.add_re,Complex.add_im,
    segment_re hw] using (show 0 ≤ 1/2+((δ:ℂ)*z).re ∧ 1/2+((δ:ℂ)*z).re ≤ 1/2-δ/2 ∧
      -(T+1) ≤ w.im+((δ:ℂ)*z).im ∧ w.im+((δ:ℂ)*z).im ≤ T+1 from
      ⟨by linarith,by linarith,by linarith [hw.2.2.1],by linarith [hw.2.2.2]⟩)

/-- On the centre line and on a parallel line just inside it we can
find a point further in where the modulus is strictly smaller. -/
theorem descent {K : ℝ} (hk : 0 < K) (hr : recovers K)
    (hn : 0 < n) (hq : q C = (2*cos l)^2) (hl : 0 ≤ l) (hl' : l < π/2)
    (hd : 0 < δ) (hd' : δ < 1/4) (hg : good C n δ T)
    (hw : w ∈ segment T) (h : drop P ε K δ w) :
    ∃ u ∈ core δ T, ‖profile Ω P ε u‖ < ‖profile Ω P ε w‖ ∧
      ‖profile Ω P ε u‖ < ‖profile Ω P ε (w-δ)‖ := by
  obtain ⟨r,t,hdr,hr',ht,hlower,hupper⟩ := h
  have hu : w-r ∈ core δ T := by
    simp only [core,HarmonicBox.box,Set.mem_ofPred_eq,Complex.sub_re,Complex.ofReal_re,
      Complex.sub_im,Complex.ofReal_im,sub_zero,segment_re hw]
    exact ⟨by linarith,by linarith,hw.2.2⟩
  have hp := norm_pos_iff.mpr (profile_ne Ω P ε hn hq hl hl' hd hg (in_region hd hu))
  have he := profile_compare Ω hq hl hl' (segment_re hw) hlower
  rw [show (n:ℝ) * -(K*t) = -(K*(n*t)) by ring] at he
  have h0 : 0 < ‖profile Ω P ε w‖ := pos_of_mul_pos_right (hp.trans_le he) (exp_pos _).le
  refine ⟨w-r,hu,he.trans_lt (mul_lt_of_lt_one_left h0 (exp_lt_one_iff.mpr
    (neg_neg_of_pos (by positivity)))),he.trans_lt ?_⟩
  let f (z : ℂ) := profile Ω P ε (w+δ*z)
  have hf : f 0 = profile Ω P ε w := by simp [f]
  have hdif : AnalyticOnNhd ℂ f (closedBall 0 2) := by
    intro z hz
    exact (profile_analytic Ω P ε (disc_maps hd hd' hw hz).2).comp
      (f := fun z : ℂ => w+δ*z) (by fun_prop)
  have hb : ∀ z ∈ closedBall (0:ℂ) 2, ‖f z‖ ≤ exp (n*t) * ‖f 0‖ := by
    intro z hz
    rw [hf]
    exact profile_compare Ω hq hl hl' (segment_re hw) (hupper _ (disc_maps hd hd' hw hz).1)
  have hz : ∀ z ∈ ball (-1:ℂ) (1/2), f z ≠ 0 := fun _ h =>
    profile_ne Ω P ε hn hq hl hl' hd hg (inner_maps hd hd' hw h)
  have hu' := hr f (n*t) (by positivity) (by rw [hf]; exact norm_pos_iff.mp h0) hdif hb hz
  simpa [f,sub_eq_add_neg] using hu'

end Quench.Potts.Pressure
end
