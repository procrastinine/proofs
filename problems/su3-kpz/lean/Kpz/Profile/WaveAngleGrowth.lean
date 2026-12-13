module

public import Kpz.Profile.WaveAngleEnergy

/-!
# Growth on smaller strips

A quadratic bound on the two exponential moments of a phase gives
a cubic first-moment bound for its continuous argument. For contour
integration this is expressed as an exponential bound of rate one,
uniform in the imaginary coordinate on every smaller closed strip.
-/

@[expose] public section
noncomputable section

open Filter Metric Set MeasureTheory Real
open scoped Topology ComplexConjugate

namespace Kpz.Profile.Cut.Angle

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f : Ω → ℂ → ℂ} {c : ℂ} {B n t : ℝ}


attribute [local irreducible] stripPhase

def slopeBound (B n t : ℝ) := 2/radius t * (2 + 16*B*n^2 / (1-t))

def growthBound (B n t : ℝ) := π + 6*exp 1 * slopeBound B n t

lemma slopeBound_nonneg (hB : 0 ≤ B) (ht : t < 1) : 0 ≤ slopeBound B n t := by
  have hr := radius_pos ht
  have hp : 0 < 1-t := by linarith
  unfold slopeBound
  positivity

lemma growthBound_pos (hB : 0 ≤ B) (ht : t < 1) : 0 < growthBound B n t := by
  have hs := slopeBound_nonneg (n := n) hB ht
  unfold growthBound
  positivity

theorem derivative_moment (hf : ∀ ω, PhasePath (f ω)) (hm : Measurable (Function.uncurry f))
    (he : EnergyBound μ f n B) (hn : 1 ≤ n) (hB : 0 ≤ B)
    (hc : |c.im| ≤ t/2) (ht : t < 1) :
    Integrable (fun ω => ‖deriv (stripPhase (f ω)) c‖) μ ∧
    ∫ ω, ‖deriv (stripPhase (f ω)) c‖ ∂μ ≤ slopeBound B n t * (1 + |c.re|)^2 := by
  have h := weighted_derivative hf hm he hn hB hc ht (p := fun _ => (1:ℝ)) (K := 1) (L := 1)
    le_rfl measurable_const (fun _ => zero_le_one) (fun _ => by norm_num) (by simp)
  simp only [one_mul,log_one,zero_add,mul_one,div_one] at h
  have hr := radius_pos ht
  have hp : 0 < 1-t := by linarith
  have hn' : 0 < n := by linarith
  have hw : n + |c.re| ≤ n * (1 + |c.re|) := by nlinarith [abs_nonneg c.re]
  refine ⟨h.1,h.2.trans ?_⟩
  unfold slopeBound
  rw [mul_assoc (2/radius t) _ ((1+|c.re|)^2)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc
    _ ≤ 2*(1+|c.re|)^2 + 2 * (8*B * (n * (1+|c.re|))^2 / (1-t)) := by
      apply add_le_add (by nlinarith [abs_nonneg c.re])
      gcongr
    _ = _ := by ring

theorem cubic_moment (hf : ∀ ω, PhasePath (f ω)) (hm : Measurable (Function.uncurry f))
    (he : EnergyBound μ f n B) (hn : 1 ≤ n) (hB : 0 ≤ B)
    (hc : |c.im| ≤ t/2) (ht : t < 1) :
    Integrable (fun ω => stripPhase (f ω) c) μ ∧
    ∫ ω, ‖stripPhase (f ω) c‖ ∂μ ≤ π + slopeBound B n t * (1 + |c.re|)^3 := by
  have hm' : Measurable (Function.uncurry fun ω => stripPhase (f ω)) := lift_measurable hm
  have hs : c ∈ strip := hc.trans_lt (by linarith : t/2 < 1/2)
  have hd (w : ℂ) (hr : |w.re| ≤ |c.re|) (hi : |w.im| ≤ |c.im|) :
      Integrable (fun ω => ‖deriv (stripPhase (f ω)) w‖) μ ∧
        ∫ ω, ‖deriv (stripPhase (f ω)) w‖ ∂μ ≤ slopeBound B n t * (1 + |c.re|)^2 := by
    obtain ⟨h₁,h₂⟩ := derivative_moment hf hm he hn hB (hi.trans hc) ht
    have hp := slopeBound_nonneg (n := n) hB ht
    refine ⟨h₁,h₂.trans ?_⟩
    gcongr
  obtain ⟨h₁,h₂⟩ := segment_first_moment hm' (fun ω => (hf ω).lift) hs
    (fun ω => (hf ω).normalized) hd
  refine ⟨h₁,h₂.trans (add_le_add le_rfl ?_)⟩
  have hp := slopeBound_nonneg (n := n) hB ht
  have hw : ‖c‖ ≤ 1 + |c.re| := by linarith [Complex.norm_le_abs_re_add_abs_im c]
  refine (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ slopeBound B n t * (1+|c.re|)^2)).trans_eq ?_
  ring

theorem exponential_moment (hf : ∀ ω, PhasePath (f ω)) (hm : Measurable (Function.uncurry f))
    (he : EnergyBound μ f n B) (hn : 1 ≤ n) (hB : 0 ≤ B)
    (hc : |c.im| ≤ t/2) (ht : t < 1) :
    Integrable (fun ω => stripPhase (f ω) c) μ ∧
    ∫ ω, ‖stripPhase (f ω) c‖ ∂μ ≤ growthBound B n t * exp |c.re| := by
  obtain ⟨hi,h⟩ := cubic_moment hf hm he hn hB hc ht
  have hp := slopeBound_nonneg (n := n) hB ht
  have hw := Real.pow_div_factorial_le_exp (1 + |c.re|) (by positivity) 3
  rw [Real.exp_add] at hw
  norm_num [Nat.factorial] at hw
  have hw' : (1 + |c.re|)^3 ≤ 6 * exp 1 * exp |c.re| := by linarith
  refine ⟨hi,h.trans ?_⟩
  rw [growthBound,add_mul]
  refine add_le_add (le_mul_of_one_le_right pi_pos.le (one_le_exp (abs_nonneg _))) ?_
  refine (mul_le_mul_of_nonneg_left hw' hp).trans_eq ?_
  ring

end Kpz.Profile.Cut.Angle
