module

public import Quench.Three.Fusion.NeutralValue

/-!
# The far value on charged eigenlines

The first and third dilogarithms approach their reflection constant.
Although W tends to zero, its logarithm is multiplied by a factor
that decays faster than the square of the height grows.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Contour Inversion Complex

namespace Frame

variable {n : ℕ} {L : Level n} {β : Bulk ell} {z t : ℂ} (D : Frame)

theorem auxiliary_zero {Y C : ℂ → ℂ} (hy : AtInfinity Y 0) (hc : QuadraticGrowth C) :
    Tendsto (fun y => auxiliary (Y (Factor.point y)) (C (Factor.point y))) atTop (𝓝 0) := by
  have h₀ : (0:ℂ).re < 1 := by norm_num
  have hl := li_limit (hy.limit.comp upper_point) h₀
  rw [li_zero] at hl
  have hz := ((AtInfinity.const 1).sub hy).log (by simp)
  rw [sub_zero,log_one] at hz
  have hd := hc.times_decay hz.decay upper_point upper_point
    (Eventually.of_forall fun _ => by simp [strip])
  have ht := hl.sub hd
  rw [sub_zero] at ht
  exact ht.congr fun y => by rw [auxiliary,mul_comm (C _)];rfl

variable {D}

theorem Along.charged (h : D.Along L β t) (hn : 0 < n)
    (ht : t.re = 0) (ht' : 0 < t.im) (hq : β.Quadratic) (hl : ¬L.Neutral) :
    D.scalar L t = res (2*offset) := by
  obtain ⟨E,hu,ha⟩ := L.charged_frame hn hq hl
  obtain ⟨hz,hw⟩ := L.charged_atInfinity hn hl
  have hx := X_limit hz.limit
  have hy := hw.limit.comp upper_point
  have hz' := hz.limit.comp upper_point
  have ha' := ha.limit.comp upper_point
  have hu' := hu.drive.limit.comp upper_point
  have h₁ : 0 < (1:ℂ).re := by norm_num
  have h₂ : (0:ℂ).re < 1 := by norm_num
  have hm := (tendsto_const_nhds (x := (1:ℂ))).sub hx
  have hp := (tendsto_const_nhds (x := (1:ℂ))).sub hz'
  rw [sub_self] at hm hp
  have hs := ((tendsto_const_nhds (x := 2*offset)).sub (li_limit hm h₂)).sub (li_limit hp h₂)
  have hv := hs.add (auxiliary_zero hw hu.c)
  have H := ((hv.add (pair_decay hu.b hu.drive.decay)).add (pair_decay hu.c ha.decay)).add
    hu.integral
  simp only [li_zero,sub_zero,add_zero] at H
  have hsum := hu'.add ha'
  rw [add_zero] at hsum
  refine h.at_far hu hn ht ht' H ?_
  filter_upwards [hu.along,eventual_right hx h₁,eventual_left hy h₂,eventual_right hz' h₁,
    small_principal hsum,small_principal ha'] with y ey ex yw ez hlog hlog'
  have hy₀ := Factor.point_re y
  have hx₀ := (ey.lift1 hn hy₀).2
  have hz₀ := (ey.lift3 hy₀).2
  refine ey.right hn hy₀ ex yw ez ?_ ?_
  · rw [← hx₀]; exact hlog
  rw [← hz₀]; exact hlog'

open Classical in
def endNumber (L : Level n) := if L.Neutral then neutralNumber else 2*offset

theorem Along.far_value (h : D.Along L β t) (hn : 0 < n)
    (ht : t.re = 0) (ht' : 0 < t.im) (hq : β.Quadratic) :
    D.scalar L t = res (endNumber L) := by
  unfold endNumber
  split
  next hl => exact h.neutral hn ht ht' hq hl
  next hl => exact h.charged hn ht ht' hq hl

end Frame

end Quench.Potts.Three.Spectral
end
