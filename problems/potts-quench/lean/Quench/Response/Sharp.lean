module

public import Quench.Response.WeakUniform
public import Quench.Response.EndpointWeight
public import Quench.Response.EnergyCurve

/-!
# A spatially windowed response with a sharp time endpoint

We test each laboratory spectrum by a plane wave with a smooth spatial
window. Integrating to an arbitrary signed time gives one inverse power
of the energy. Two integrations by parts in the spatial variable give
the remaining weight required for uniform convergence.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped ContDiff

namespace Quench

def sharp (u s : ℝ) := ∫ t in (0:ℝ)..s, wave u t

theorem sharp_continuous : Continuous (Function.uncurry sharp) := by
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun z : ℝ × ℝ => wave z.1) (s := Prod.snd) _ continuous_snd
  unfold Function.uncurry wave
  fun_prop

theorem norm_sharp (u s : ℝ) : ‖sharp u s‖ ≤ |s| := by
  simpa only [one_mul, sub_zero, sharp] using intervalIntegral.norm_integral_le_of_norm_le_const
    (f := wave u) (a := 0) (b := s) (fun t _ => (norm_wave u t).le)

theorem sharp_energy (u s : ℝ) : |u| * ‖sharp u s‖ ≤ 2 := by
  have he : (u : ℂ) * I * sharp u s = wave u s - wave u 0 := by
    rw [sharp, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => wave_deriv u t)
      ((continuous_const.mul (wave_continuous u)).intervalIntegrable _ _)
  have h := norm_sub_le (wave u s) (wave u 0)
  rw [← he, norm_mul, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    norm_wave, norm_wave, one_add_one_eq_two] at h
  exact h

theorem sharp_decay (u s : ℝ) : ‖sharp u s‖ ≤ (2 + |s|) * (1 + |u|)⁻¹ := by
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  nlinarith [norm_sharp u s, sharp_energy u s]

theorem translated_softWeight (p κ : ℝ) :
    softWeight (p-κ) ≤ (1 + |κ|)^2 * softWeight p := by
  have h : (1 + |p-κ|)⁻¹ ≤ (1 + |κ|) * (1 + |p|)⁻¹ := by
    rw [← div_eq_mul_inv, inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div,
      le_div_iff₀ (by positivity)]
    have ht := abs_add_le (p-κ) κ
    rw [sub_add_cancel] at ht
    nlinarith [mul_nonneg (abs_nonneg (p-κ)) (abs_nonneg κ)]
  unfold softWeight
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) h _

def endpointProbe (χ : ℝ → ℝ) (y : ℝ × ℝ) (q : Lab) :=
  I * (packet χ (q.1-y.1) * sharp (-q.2) y.2 - packet χ (-q.1-y.1) * sharp q.2 y.2)

def endpoint (ν : Measure Lab) (χ : ℝ → ℝ) (y : ℝ × ℝ) :=
  ∫ q, endpointProbe χ y q ∂ν

variable {χ : ℝ → ℝ} {w : Lab → ℝ}

theorem endpointProbe_continuous (hc : Continuous χ) (hk : HasCompactSupport χ) :
    Continuous (Function.uncurry (endpointProbe χ)) := by
  have h := packet_continuous hc hk
  unfold Function.uncurry endpointProbe
  refine continuous_const.mul ((Continuous.mul (h.comp (by fun_prop)) ?_).sub
    (Continuous.mul (h.comp (by fun_prop)) ?_))
  · exact sharp_continuous.comp
      (show Continuous (fun t : (ℝ × ℝ) × Lab => (-t.2.2,t.1.2)) by fun_prop)
  · exact sharp_continuous.comp
      (show Continuous (fun t : (ℝ × ℝ) × Lab => (t.2.2,t.1.2)) by fun_prop)

theorem packet_bound (hs : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p, ‖packet χ p‖ ≤ C * softWeight p := by
  obtain ⟨C,hC⟩ := packet_decay hs hk
  exact ⟨C,by simpa using (norm_nonneg _).trans (hC 0),hC⟩

theorem endpointProbe_bound {C : ℝ} (hC : 0 ≤ C) (hb : ∀ p, ‖packet χ p‖ ≤ C * softWeight p)
    (y : ℝ × ℝ) (q : Lab) :
    ‖endpointProbe χ y q‖ ≤ 2 * (C * (1+|y.1|)^2 * (2+|y.2|)) * windowWeight q := by
  have hp (p : ℝ) : ‖packet χ (p-y.1)‖ ≤ C * ((1+|y.1|)^2 * softWeight p) :=
    (hb _).trans (mul_le_mul_of_nonneg_left (translated_softWeight p y.1) hC)
  have h (p E : ℝ) :
      ‖packet χ (p-y.1) * sharp E y.2‖ ≤
        C * (1+|y.1|)^2 * (2+|y.2|) * ((1+|E|)⁻¹ * softWeight p) := by
    rw [norm_mul]
    exact (mul_le_mul (hp p) (sharp_decay E y.2) (norm_nonneg _)
      ((norm_nonneg _).trans (hp p))).trans_eq (by ring)
  rw [endpointProbe, norm_mul, norm_I, one_mul]
  refine (norm_sub_le _ _).trans ((add_le_add (h q.1 (-q.2)) (h (-q.1) q.2)).trans_eq ?_)
  simp only [windowWeight, spaceWeight, softWeight, abs_neg]
  ring

theorem endpointProbe_controlled (hs : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ)
    (hw : windowWeight ≤ w) (y : ℝ × ℝ) : Controlled w (endpointProbe χ y) := by
  obtain ⟨C,hC,hb⟩ := packet_bound hs hk
  exact ⟨(endpointProbe_continuous hs.continuous hk).comp
    (continuous_const.prodMk continuous_id), _, fun q => (endpointProbe_bound hC hb y q).trans
      (mul_le_mul_of_nonneg_left (hw q) (by positivity))⟩

/-- The endpoint can be taken uniformly in momentum and signed time on compact sets. -/
theorem WeightedLimit.endpoint {ι : Type*} {l : Filter ι} {ν : ι → Measure Lab} {σ : Measure Lab}
    (h : WeightedLimit ν l w σ) (hw : PositiveWeight w) (he : windowWeight ≤ w)
    (hs : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ) {H : Set (ℝ × ℝ)} (hH : IsCompact H) :
    TendstoUniformlyOn (fun i => Quench.endpoint (ν i) χ) (Quench.endpoint σ χ) l H := by
  obtain ⟨C,hC,hb⟩ := packet_bound hs hk
  obtain ⟨M,hM⟩ := hH.exists_bound_of_continuousOn
    (show ContinuousOn (fun y => 2 * (C * (1+|y.1|)^2 * (2+|y.2|))) H by fun_prop)
  refine h.uniform hw hH (endpointProbe_continuous hs.continuous hk) (abs_nonneg M)
    (fun y hy q => (endpointProbe_bound hC hb y q).trans ?_)
  have hpos : 0 ≤ windowWeight q :=
    mul_nonneg (by positivity) (spaceWeight_labWeight.pos q).le
  exact mul_le_mul ((le_abs_self _).trans ((hM y hy).trans (le_abs_self M)))
    (he q) hpos (abs_nonneg _)

end Quench
end
