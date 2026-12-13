module

public import Quench.Three.Fusion.FarFlux

/-!
# Analytic choices at large height for both charge sectors

A logarithm near the negative real axis is chosen by taking the
logarithm of the opposite argument and adding iπ. At the charged
limit only the logarithm of −Z must be small.
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Potts.Three.Spectral

open Complex Inversion Contour

def negativeLog (z : ℂ) := log z + frequency

theorem negativeLog_exp {z : ℂ} (h : z ≠ 0) : exp (negativeLog z) = -z := by
  rw [negativeLog,exp_add,exp_log h,frequency,exp_pi_mul_I,mul_neg_one]

theorem negativeLog_lifts {f : ℂ → ℂ} {z : ℂ} (h : AnalyticAt ℂ f z) (hp : f z ∈ slitPlane) :
    LogAt (fun t => -f t) (fun t => negativeLog (f t)) z := by
  refine ⟨(h.clog hp).add analyticAt_const,?_⟩
  filter_upwards [h.continuousAt.eventually_ne (slitPlane_ne_zero hp)] with t ht
  exact negativeLog_exp ht

theorem AtInfinity.negative_log {f : ℂ → ℂ} {a : ℂ} (h : AtInfinity f a)
    (ha : a ∈ slitPlane) : AtInfinity (fun t => negativeLog (f t)) (negativeLog a) :=
  (h.log ha).add (AtInfinity.const frequency)

theorem AtInfinity.negative_lifts {f : ℂ → ℂ} {a : ℂ} (h : AtInfinity f a)
    (ha : a ∈ slitPlane) :
    ∀ᶠ t in upper, LogAt (fun t => -f t) (fun t => negativeLog (f t)) t := by
  filter_upwards [h.analytic,h.limit.eventually (isOpen_slitPlane.mem_nhds ha)] with t ht hp
  exact negativeLog_lifts ht hp

namespace Level

variable {n : ℕ} (L : Level n) {β : Bulk ell}

theorem neutral_frame (hn : 0 < n) (hq : β.Quadratic) (hl : L.Neutral) :
    ∃ D : Frame, D.Far L β ∧ AtInfinity D.a (negativeLog 2) ∧
      AtInfinity D.c (negativeLog 3) := by
  obtain ⟨b,hb,hb'⟩ := L.B_endLog hq
  obtain ⟨hz,hw⟩ := L.neutral_atInfinity hn hl
  have h₂ : (2:ℂ) ∈ slitPlane := Or.inl (by norm_num)
  have h₃ : (3:ℂ) ∈ slitPlane := Or.inl (by norm_num)
  have ha := hz.negative_log h₂
  have hc := hw.negative_log h₃
  refine ⟨⟨driveLog n,b,_,_⟩,⟨rfl,hb,ha.deriv_decay,QuadraticGrowth.of_limit hc.limit,?_⟩,ha,hc⟩
  filter_upwards [hb',hz.negative_lifts h₂,hw.negative_lifts h₃,
    upper_im.eventually (eventually_gt_atTop 0)] with t ht ha hc hp hs
  exact ⟨driveLog_lifts hp,ht hs,ha,hc⟩

theorem charged_frame (hn : 0 < n) (hq : β.Quadratic) (hl : ¬L.Neutral) :
    ∃ D : Frame, D.Far L β ∧ AtInfinity D.a 0 := by
  obtain ⟨b,hb,hb'⟩ := L.B_endLog hq
  obtain ⟨c,hc,hc'⟩ := L.w_endLog
  have hz := (L.charged_atInfinity hn hl).1
  have ha := hz.log one_mem_slitPlane
  rw [log_one] at ha
  refine ⟨⟨driveLog n,b,_,c⟩,⟨rfl,hb,ha.deriv_decay,hc,?_⟩,ha⟩
  filter_upwards [hb',hc',hz.log_lifts one_mem_slitPlane,
    upper_im.eventually (eventually_gt_atTop 0)] with t ht hc ha hp hs
  exact ⟨driveLog_lifts hp,ht hs,ha,hc hs⟩

end Level

end Quench.Potts.Three.Spectral
end
