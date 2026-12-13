module

public import Kpz.Profile.WaveMomentumSpatial

/-!
# The covariance determined by a limiting response

Testing one time against every spatial translate determines the average
squared chord even when the response is only measurable. In particular
the averaged chord is integrable on the cut measure.
-/

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology ENNReal

namespace Kpz.Profile.UniformColour.Certificate.Clock.Packet

variable {Ω : Type*} [MeasurableSpace Ω] {P : Packet Ω}
  {R : ℝ → ℝ} {M : ℝ → ℝ → ℝ} {C : ℝ}

theorem OneTime.cut_momentum (ht : P.OneTime M) :
    P.toCut.ν.map (fun y => -P.p 0 y) = momentumMeasure := by
  have hp := P.momentum 0
  have hi : (P.law : Measure Ω).map (fun y => -P.p 0 y) = packetMeasure := by
    change (P.law : Measure Ω).map (Neg.neg ∘ P.p 0) = _
    rw [← Measure.map_map measurable_neg hp,ht.momentum,
      Measure.map_map measurable_neg measurable_neg]
    simp
  have he : (fun y => cutWeight (P.p 0 y)) = (fun y => cutWeight (-P.p 0 y)) := by
    simp only [cutWeight_neg]
  dsimp only [toCut]
  have hm : Measurable (fun y => -P.p 0 y) := hp.neg
  rw [he,map_density _ hm cutWeight_measurable,hi,packet_unweight]

def frequencyCost (P : Packet Ω) (R : ℝ → ℝ) (x : ℝ) (y : Ω) :=
  loss (x*P.p 0 y) (R (-P.p 0 y) : ℂ)

theorem real_average {Z : Ω → ℝ} (hf : P.toCut.Finite)
    (hZ : Measurable Z) (hu : ∀ y, |Z y| ≤ 1)
    (hu' : ∀ s, (∫ y, phase (s*P.p 0 y)*phase (P.ω y) ∂(P.law : Measure Ω)) =
      ∫ y, phase (s*P.p 0 y)*(Z y : ℂ) ∂(P.law : Measure Ω)) (x : ℝ) :
    Integrable (fun y => loss (x*P.p 0 y) (Z y : ℂ)) P.toCut.ν ∧
    (∫ y, loss (x*P.p 0 y) (Z y : ℂ) ∂P.toCut.ν) = P.toCut.limitNorm x ^ 2 := by
  have h₁ : Measurable (fun y => phase (P.ω y)) := by
    have hv := P.frequency
    unfold phase
    fun_prop
  have h₂ : Measurable (fun y => (Z y : ℂ)) :=
    hZ.complex_ofReal
  have h₃ (y : Ω) : ‖(Z y : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact hu y
  have h₄ (y : Ω) : ‖phase (P.ω y)‖ ≤ 1 := (Complex.norm_exp_I_mul_ofReal _).le
  have he := error_eq (P := P) h₁ h₄ h₂ h₃ hu' x
  have hi := error_integrable (P := P) h₁ h₄ h₂ h₃ hu' x
  simp_rw [loss_phase] at he hi
  rw [Cut.limitNorm,second_norm (hf.1 x)]
  exact ⟨hi.mp ((memLp_two_iff_integrable_sq_norm (hf.1 x).aestronglyMeasurable).mp (hf.1 x)),
    he.symm⟩

namespace OneTime

variable (ht : P.OneTime M) (hm : ∀ᶠ N in atTop, Measurable (M N))
  (hb : ∀ᶠ N in atTop, ∀ k, |M N k| ≤ 1+C*k^2)
  (hf : P.toCut.Finite)
  (hR : Measurable R) (hu : ∀ k, |R k| ≤ 1)
  (hL : ∀ k, Tendsto (fun N => M N k) atTop (𝓝 (R k)))

include ht hm hb hf hR hu hL

theorem frequency (x : ℝ) :
    Integrable (P.frequencyCost R x) P.toCut.ν ∧
    (∫ y, P.frequencyCost R x y ∂P.toCut.ν) = P.toCut.limitNorm x ^ 2 := by
  exact real_average (Z:=fun y => R (-P.p 0 y)) hf (hR.comp (P.momentum 0).neg)
    (fun _ => hu _) (ht.test_response hm hb hR (.of_forall hL)) x

end OneTime

end Kpz.Profile.UniformColour.Certificate.Clock.Packet

