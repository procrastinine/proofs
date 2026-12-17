import Kpz.YangianCorrected.JetFusion

/-!
# Jets of inverse matrices on a disc
-/

noncomputable section
namespace Kpz.Yangian.Corrected.Jet
open Filter Topology Asymptotics Metric PowerSeries

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
  {P B : PowerSeries A} {f : ℂ → A} {n : ℕ} {b : ℝ}

theorem reciprocal (hf : Jet n f P) (hb : 0 < b)
    (hd : DifferentiableOn ℂ f (ball 0 b)) (hi : ∀ z, ‖z‖ < b → IsUnit (f z))
    (he : B*P=1) : Jet n (fun z => Ring.inverse (f z)) B := by
  have hc : ContinuousAt (fun z => Ring.inverse (f z)) 0 := by
    have h := hd.inverse (fun z hz => hi z (by simpa [mem_ball] using hz))
    exact h.continuousOn.continuousAt (ball_mem_nhds _ hb)
  have ha := (jet_partial (m:=n) B).mul hf
  rw [he] at ha
  refine ⟨hc,?_⟩
  have h₁ := (Jet.one.cancel ha).mul_isBigO
    (isBigO_const_of_tendsto hc.tendsto (one_ne_zero : (1:ℝ) ≠ 0))
  simp only [mul_one] at h₁
  refine h₁.congr' ?_ EventuallyEq.rfl
  filter_upwards [ball_mem_nhds (0:ℂ) hb] with z hz
  rw [mem_ball,dist_zero_right] at hz
  rw [sub_mul,one_mul,mul_assoc,Ring.mul_inverse_cancel _ (hi _ hz),mul_one]

end Kpz.Yangian.Corrected.Jet

