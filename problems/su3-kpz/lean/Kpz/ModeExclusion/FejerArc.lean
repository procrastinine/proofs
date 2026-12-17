import Kpz.ModeExclusion.Scheffe
import Kpz.ModeExclusion.FejerPacket
import Kpz.ModeExclusion.GaugePacket

/-!
# Passing the short-arc estimate to a continuous packet
-/

noncomputable section
open Finset Real MeasureTheory Filter Topology Kpz.Transport
open Kpz.Profile.UniformColour Kpz.Profile.UniformColour.Certificate.Clock
open scoped ENNReal

namespace Kpz.Profile.Gauge.Rectangular

variable {P R L h x y : ℝ} {j : ℕ}


variable {F G : ℝ → ℝ}

def average (F : ℝ → ℝ) (P L s : ℝ) :=
  ∫ z, rho z * component F P L s z

lemma combined_limit (hc : Continuous F) (hb : ∀ p, |F p| ≤ 1) (he : Function.Even F)
    (P : ℝ) (hR : 0 < R) (s : ℝ) :
    Tendsto (fun j : ℕ => test F R s (trig cos P R j) + test F R s (trig sin P R j))
      atTop (𝓝 (average F P (R^2) s)) := by
  let g (p : ℝ) := cos (4*s*p)*F p
  have hm : Measurable g := by unfold g; fun_prop
  have hgb (p : ℝ) : |g p| ≤ 1 := by
    unfold g
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans (hb p)
  have hge (p : ℝ) : g (-p) = g p := by simp only [g,mul_neg,cos_neg,he p]
  have ht := bounded_test (f:=fun j => density j P R) (u:=packetDensity P R) (μ:=volume)
    (fun j => density_nonneg j P R) (packet_nonneg P R)
    ((eventually_gt_atTop 0).mono fun _ hj => density_mass P hR hj)
    (packet_integrable P hR) (packet_mass P hR)
    ((volume.ae_ne (0:ℝ)).mono fun _ hp => tendsto_density P hR hp) hm hgb
  have ha : (∫ p, packetDensity P R p * g p) = average F P (R^2) s := by
    rw [packet_integral P hR hm hgb hge,average]
    refine integral_congr_ae (.of_forall fun z => ?_)
    have hx (x : ℝ) : g x = F x * cos (4*x*s) := by unfold g; rw [mul_right_comm (4:ℝ),mul_comm]
    simp only [hx,component]
  rw [ha] at ht
  refine ht.congr (fun j => ?_)
  obtain ⟨hi,hs⟩ := spectrum_integral hc.measurable hb j P R s
  refine Eq.trans ?_ ((fromMomentum hi).2.trans hs)
  exact integral_congr_ae (.of_forall fun p => by simp only [density,g,mul_assoc])

lemma average_arc (h : ShortArc G) (hc : Continuous (response G))
    (hb : ∀ p, |response G p| ≤ 1) (he : Function.Even (response G)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (P R s : ℝ), 1 ≤ R → s ∈ Set.Icc (0:ℝ) 1 →
    |average (response G) P (R^2) s-average (response G) P (R^2) 0| ≤ C*R*s := by
  obtain ⟨C,hC,hu⟩ := h
  refine ⟨2*C,by positivity,?_⟩
  intro P R s hR hs
  have hR' := zero_lt_one.trans_le hR
  have hv := combined_limit hc hb he P hR'
  refine le_of_tendsto ((hv s).sub (hv 0)).abs ?_
  filter_upwards [eventually_gt_atTop 0] with j hj
  let _ : NeZero j := ⟨hj.ne'⟩
  rw [add_sub_add_comm]
  refine (abs_add_le _ _).trans ?_
  have hi := hu (trig cos P R j) (fun _ => abs_cos_le_one _) hR hs
  have hq := hu (trig sin P R j) (fun _ => abs_sin_le_one _) hR hs
  exact (add_le_add hi hq).trans_eq (by ring)

end Kpz.Profile.Gauge.Rectangular
