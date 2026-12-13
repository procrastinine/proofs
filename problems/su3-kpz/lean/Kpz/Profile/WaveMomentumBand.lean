module

public import Kpz.Profile.WaveMomentumCovariance
public import Kpz.Profile.WaveMomentumTent

/-!
# Testing the response on a bounded interval of momenta

The change of height from its value at the origin is an average of
the response against a nonnegative chord. On an interval away from
zero the resulting error is at most the uniform error times the length
of the spatial increment. Both complementary intervals are controlled
without a modulus of the response.
-/

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology ENNReal

namespace Kpz.Profile.UniformColour.Certificate.Clock

/-- Comparing cosine transforms on a fixed band controls the associated
increments, uniformly in the scale of the trial density. -/
theorem band_increment {R w : ℝ → ℝ} {a l H ε : ℝ}
    (hR : Measurable R) (hu : ∀ k, |R k| ≤ 1)
    (hw : Shape w) (hn : ∀ y, 0 ≤ w y) (hi : Integrable (fun y => |y| * w y))
    (hl : 0 < l) (hH : 0 < H) (he : 0 ≤ ε)
    (hclose : ∀ k, |k| ∈ Icc l H → |R k - cosine w (a*k)| ≤ ε) (x : ℝ) :
    |cosineIncrement R x - (potential w a x - potential w a 0)| ≤
      ε*|x| + l*x^2 + 4/H := by
  have hm : Measurable (fun k => cosine w (a*k)) :=
    (cosine_measurable hw).comp (measurable_id.const_mul a)
  have hj := increment_integrable hm (fun k => cosine_abs hw hn _) x
  have hk := increment_integrable hR hu x
  obtain ⟨hs₁,hs₂⟩ := chord_mass x
  obtain ⟨hl₁,hl₂⟩ := Window.low_cost hl x
  obtain ⟨hH₁,hH₂⟩ := Window.high_cost hH
  rw [← cosine_potential hw hn hi]
  unfold cosineIncrement
  rw [← integral_sub hk hj,← Real.norm_eq_abs]
  have h₁ : Integrable (fun k => ε*‖1-phase (x*k)‖^2 +
      Window.low l x k) momentumMeasure := (hs₁.const_mul _).add hl₁
  have h₂ : Integrable (fun k => ε*‖1-phase (x*k)‖^2 +
      Window.low l x k + Window.high H k) momentumMeasure := h₁.add hH₁
  refine (norm_integral_le_of_norm_le h₂ ?_).trans ?_
  · filter_upwards with k
    rw [Real.norm_eq_abs,← mul_sub,abs_mul,abs_of_nonneg (sq_nonneg _)]
    simpa only [Window.low, Window.high, abs_neg, mul_neg, neg_sq] using
      Window.bound (hu _) (cosine_abs hw hn _) he (hclose k) x
  rw [integral_add h₁ hH₁,integral_add (hs₁.const_mul _) hl₁,integral_const_mul,hs₂]
  exact add_le_add (add_le_add le_rfl hl₂) hH₂

namespace Packet

variable {Ω : Type*} [MeasurableSpace Ω] {P : Packet Ω}
  {R : ℝ → ℝ} {M : ℝ → ℝ → ℝ} {C a l H ε : ℝ} {w : ℝ → ℝ}

def increment (P : Packet Ω) (R : ℝ → ℝ) (x : ℝ) :=
  ∫ y, ‖1-phase (x*P.p 0 y)‖^2 * R (-P.p 0 y) ∂P.toCut.ν

lemma loss_difference (x k u : ℝ) :
    loss (x*k) (u:ℂ) - loss (0*k) (u:ℂ) = ‖1-phase (x*k)‖^2 * u := by
  rw [loss_real,loss_real,(Window.chord_cost _ _).1,zero_mul,cos_zero]
  ring

namespace OneTime

theorem increment_eq_cosineIncrement (ht : P.OneTime M) (hR : Measurable R) (x : ℝ) :
    P.increment R x = cosineIncrement R x := by
  have hp : Measurable (fun y => -P.p 0 y) := (P.momentum 0).neg
  rw [cosineIncrement, ← ht.cut_momentum, integral_map hp.aemeasurable
    (show Measurable (fun k => ‖1-phase (x*k)‖^2 * R k) by unfold phase; fun_prop).aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with y
  rw [(Window.chord_cost _ _).1,(Window.chord_cost _ _).1,mul_neg,cos_neg]

theorem band_increment (ht : P.OneTime M)
    (_hs : ScaleLaw P.toCut) (_hc : UnitCost P.toCut)
    (hR : Measurable R) (hu : ∀ k, |R k| ≤ 1)
    (hw : Shape w) (hn : ∀ y, 0 ≤ w y) (hi : Integrable (fun y => |y| * w y))
    (hl : 0 < l) (hH : 0 < H) (he : 0 ≤ ε)
    (hclose : ∀ k, |k| ∈ Icc l H → |R k - cosine w (a*k)| ≤ ε) (x : ℝ) :
    |P.increment R x - (potential w a x - potential w a 0)| ≤
      ε*|x| + l*x^2 + 4/H := by
  rw [ht.increment_eq_cosineIncrement hR]
  exact Clock.band_increment hR hu hw hn hi hl hH he hclose x

variable (ht : P.OneTime M) (hm : ∀ᶠ N in atTop, Measurable (M N))
  (hb : ∀ᶠ N in atTop, ∀ k, |M N k| ≤ 1+C*k^2)
  (hf : P.toCut.Finite) (hs : ScaleLaw P.toCut) (hc : UnitCost P.toCut)
  (hR : Measurable R) (hu : ∀ k, |R k| ≤ 1)
  (hL : ∀ k, Tendsto (fun N => M N k) atTop (𝓝 (R k)))

include ht hm hb hf hR hu hL

theorem difference (x : ℝ) :
    P.toCut.limitNorm x^2 - P.toCut.limitNorm 0^2 = P.increment R x := by
  have h := ht.frequency hm hb hf hR hu hL
  rw [← (h x).2,← (h 0).2,← integral_sub (h x).1 (h 0).1]
  exact integral_congr_ae (.of_forall fun _ => loss_difference _ _ _)

include hs hc

theorem band (hw : Shape w) (hn : ∀ y, 0 ≤ w y) (hi : Integrable (fun y => |y| * w y))
    (hl : 0 < l) (hH : 0 < H) (he : 0 ≤ ε)
    (hclose : ∀ k, |k| ∈ Icc l H → |R k - cosine w (a*k)| ≤ ε) (x : ℝ) :
    |(P.toCut.limitNorm x^2 - P.toCut.limitNorm 0^2) - (potential w a x - potential w a 0)| ≤
      ε*|x| + l*x^2 + 4/H := by
  rw [ht.difference hm hb hf hR hu hL]
  exact ht.band_increment hs hc hR hu hw hn hi hl hH he hclose x

end OneTime

end Packet

end Kpz.Profile.UniformColour.Certificate.Clock


