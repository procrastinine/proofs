module

public import Quench.Three.Fusion.AtInfinity
public import Quench.Three.Fusion.RadialModel
public import Quench.Three.Fusion.Drive

/-!
# The analytic limits of the three transfer quantities

For Z and W the values at the added point are fixed by the actual
colour cycle. The scalar drive and its chosen logarithm also extend
as analytic functions of the radial coordinate.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Complex Contour

variable {n : ℕ}

theorem AtInfinity.of_model {f g : ℂ → ℂ} {a : ℂ} (hg : AnalyticAt ℂ g 0)
    (he : ∀ᶠ t in upper, f t = g (radial t)) (h : Tendsto f upper (𝓝 a)) : AtInfinity f a :=
  ⟨g,hg,tendsto_nhds_unique (hg.continuousAt.tendsto.comp upper_radial) (h.congr' he),he⟩

theorem driveLog_atInfinity (n : ℕ) : AtInfinity (driveLog n) 0 := by
  have h₁ := (AtInfinity.const 1).sub AtInfinity.mode_coord
  have h₂ := (AtInfinity.const 1).add AtInfinity.mode_coord
  have hx := (AtInfinity.const (((2*n : ℕ) : ℂ))).mul
    ((h₁.log (by simp)).sub (h₂.log (by simp)))
  unfold driveLog
  simpa only [sub_zero,add_zero,log_one,sub_self,mul_zero] using hx

theorem drive_atInfinity : AtInfinity (drive n) 1 := by
  have hx := (driveLog_atInfinity n).comp (k := exp) (differentiable_exp.analyticAt _)
  rw [exp_zero] at hx
  obtain ⟨g,hg,h₀,h⟩ := hx
  refine ⟨g,hg,h₀,?_⟩
  filter_upwards [h,upper_im.eventually (eventually_gt_atTop 0)] with t ht hp
  rw [← driveLog_exp hp]
  exact ht

namespace Level

variable (L : Level n)

theorem z_atInfinity {a : ℂ} (h : Tendsto L.z upper (𝓝 a)) : AtInfinity L.z a := by
  refine AtInfinity.of_model L.zModel_analytic ?_ h
  filter_upwards [upper_im.eventually (eventually_gt_atTop 0)] with t ht
  exact (L.zModel_at ht.ne').symm

theorem w_atInfinity {a : ℂ} (h : Tendsto L.w upper (𝓝 a)) : AtInfinity L.w a :=
  AtInfinity.of_model L.wModel_analytic (Eventually.of_forall fun t => (L.wModel_at t).symm) h

theorem neutral_atInfinity (hn : 0 < n) (hL : L.Neutral) :
    AtInfinity L.z 2 ∧ AtInfinity L.w 3 := by
  obtain ⟨hz,hw⟩ := L.far_neutral hn (f := id) upper_im hL
  exact ⟨L.z_atInfinity hz,L.w_atInfinity hw⟩

theorem charged_atInfinity (hn : 0 < n) (hL : ¬ L.Neutral) :
    AtInfinity (fun t => -L.z t) 1 ∧ AtInfinity (fun t => -L.w t) 0 := by
  obtain ⟨hz,hw⟩ := L.far_charged hn (f := id) upper_im hL
  exact ⟨by simpa using (L.z_atInfinity hz).neg,by simpa using (L.w_atInfinity hw).neg⟩

end Level

end Quench.Potts.Three.Spectral
end
