module

public import Quench.Three.Fusion.ScalarLimit

/-!
# The far value on neutral eigenlines

The product with the drive logarithm vanishes even if the logarithm
of B is unbounded. The remaining terms use the limits −2 and −3 and
the logarithms chosen from the upper side of the negative axis.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Contour Inversion Complex

namespace Frame

variable {n : ℕ} {L : Level n} {β : Bulk ell} {z t : ℂ} (D : Frame)

def neutralNumber :=
  leftValue (-2) (-3) (-2) 0 (negativeLog 2) (negativeLog 3) (negativeLog 3+negativeLog 3)

theorem X_limit {a : ℂ} (h : Tendsto (fun t => -L.z t) upper (𝓝 a)) :
    Tendsto (fun y => X L (Factor.point y)) atTop (𝓝 a) := by
  have ht := (drive_atInfinity (n := n)).limit.mul h
  rw [one_mul] at ht
  simpa only [Function.comp_def,mul_neg,X] using ht.comp upper_point

variable {D}

theorem Along.neutral (h : D.Along L β t) (hn : 0 < n)
    (ht : t.re = 0) (ht' : 0 < t.im) (hq : β.Quadratic) (hl : L.Neutral) :
    D.scalar L t = res neutralNumber := by
  obtain ⟨E,hu,ha,hc⟩ := L.neutral_frame hn hq hl
  obtain ⟨hz,hw⟩ := L.neutral_atInfinity hn hl
  have hx := X_limit hz.neg.limit
  have hy := hw.neg.limit.comp upper_point
  have hz' := hz.neg.limit.comp upper_point
  have ha' := ha.limit.comp upper_point
  have hc' := hc.limit.comp upper_point
  have h₁ : (-(2:ℂ)).re < 1 := by norm_num
  have h₂ : (-(3:ℂ)).re < 1 := by norm_num
  have hu' := hu.drive.limit.comp upper_point
  have hs := core_limit hy hz' ha' hc' (pair_limit hc.limit) h₂ h₁
  have hv := ((li_limit hx h₁).sub ((complement_limit hx h₁).mul (hu'.add ha'))).add hs
  have hb := pair_decay hu.b hu.drive.decay
  have H := (hv.add hb).add hu.integral
  rw [add_zero,add_zero] at H
  refine h.at_far hu hn ht ht' H ?_
  filter_upwards [eventual_left hx h₁,eventual_left hy h₂,eventual_left hz' h₁]
    with y h₁ h₂ h₃
  exact E.left L h₁ h₂ h₃

end Frame

end Quench.Potts.Three.Spectral
end
