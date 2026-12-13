module

public import Kpz.Profile.WaveLevy
public import Kpz.Profile.WaveUniformCut
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Convergence of finite packets with a positive total mass

Adding a constant to a bounded signed response makes it a positive
density. Its Fourier transform at zero gives the mass, so Lévy's
theorem can be applied after normalization. No regularity of the
densities is required.
-/

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology ENNReal BoundedContinuousFunction

namespace Kpz.Profile.UniformColour.Certificate.Clock

namespace Weak

private lemma probability {μ : Measure ℝ} (h : 0 < μ.real univ) :
    IsProbabilityMeasure (ENNReal.ofReal ((μ.real univ)⁻¹) • μ) := by
  have hp := ENNReal.toReal_pos_iff.mp h
  constructor
  rw [smul_apply,smul_eq_mul,ENNReal.ofReal_inv_of_pos h,measureReal_def,
    ENNReal.ofReal_toReal hp.2.ne,ENNReal.inv_mul_cancel hp.1.ne' hp.2.ne]

private def normalizedLaw (μ : Measure ℝ) (h : 0 < μ.real univ) : ProbabilityMeasure ℝ :=
  ⟨_,probability h⟩

private def originLaw : ProbabilityMeasure ℝ := ⟨Measure.dirac 0,inferInstance⟩

private def unitLaw (μ : Measure ℝ) : ProbabilityMeasure ℝ :=
  if h : 0 < μ.real univ then normalizedLaw μ h else originLaw

private lemma char_unit {μ : Measure ℝ} (h : 0 < μ.real univ) (s : ℝ) :
    charFun (unitLaw μ : Measure ℝ) s = (μ.real univ)⁻¹ • charFun μ s := by
  rw [unitLaw,dite_eq_left h]
  change charFun (ENNReal.ofReal ((μ.real univ)⁻¹) • μ) s = _
  rw [charFun_apply_real,charFun_apply_real,integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr h.le)]

private lemma test_unit {μ : Measure ℝ} (h : 0 < μ.real univ) (g : ℝ →ᵇ ℝ) :
    (∫ k, g k ∂μ) = μ.real univ * ∫ k, g k ∂(unitLaw μ : Measure ℝ) := by
  rw [unitLaw,dite_eq_left h]
  change _ = μ.real univ * ∫ k, g k ∂(ENNReal.ofReal ((μ.real univ)⁻¹) • μ)
  rw [integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr h.le),
    smul_eq_mul,mul_inv_cancel_left₀ h.ne']

private theorem levy {μ : ℝ → Measure ℝ} {ν : Measure ℝ} (hp : 0 < ν.real univ)
    (h : ∀ s, Tendsto (fun N => charFun (μ N) s) atTop (𝓝 (charFun ν s)))
    (g : ℝ →ᵇ ℝ) :
    Tendsto (fun N => ∫ k, g k ∂μ N) atTop (𝓝 (∫ k, g k ∂ν)) := by
  have hs : Tendsto (fun N => (μ N).real univ) atTop (𝓝 (ν.real univ)) := by
    simpa only [charFun_zero,Complex.ofReal_re,Function.comp_def] using
      (Complex.continuous_re.continuousAt.tendsto.comp (h 0))
  have he := hs.eventually (lt_mem_nhds hp)
  have ht : Tendsto (fun N => unitLaw (μ N)) atTop (𝓝 (unitLaw ν)) := by
    apply Frequency.tendsto_of_characteristic
    intro s
    rw [char_unit hp]
    refine ((hs.inv₀ hp.ne').smul (h s)).congr' ?_
    filter_upwards [he] with N hN
    exact (char_unit hN s).symm
  rw [test_unit hp]
  refine (hs.mul (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht g)).congr' ?_
  filter_upwards [he] with N hN
  exact (test_unit hN g).symm

variable {Ω : Type*} [MeasurableSpace Ω] {p : Ω → ℝ} {a : Ω → ℝ}

private def tilt (η : Measure Ω) (p a : Ω → ℝ) :=
  (η.withDensity (fun y => ENNReal.ofReal (a y))).map p

private lemma char_tilt (η : Measure Ω) (hp : Measurable p) (ha : Measurable a)
    (hn : ∀ y, 0 ≤ a y) (s : ℝ) :
    charFun (tilt η p a) s = ∫ y, (a y:ℂ) * phase (s*p y) ∂η := by
  rw [charFun_apply_real,tilt,integral_map hp.aemeasurable (by fun_prop),
    integral_withDensity_eq_integral_toReal_smul ha.ennreal_ofReal (by simp)]
  simp only [ENNReal.toReal_ofReal (hn _),Complex.real_smul,phase,
    mul_comm Complex.I,Complex.ofReal_mul]

private lemma test_tilt (η : Measure Ω) (hp : Measurable p) (ha : Measurable a)
    (hn : ∀ y, 0 ≤ a y) (g : ℝ →ᵇ ℝ) :
    (∫ k, g k ∂tilt η p a) = ∫ y, a y * g (p y) ∂η := by
  rw [tilt,integral_map hp.aemeasurable g.continuous.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul ha.ennreal_ofReal (by simp)]
  simp only [ENNReal.toReal_ofReal (hn _),smul_eq_mul]

theorem bounded {η : Measure Ω} {A : ℝ → Ω → ℝ} (hp : Measurable p)
    (ha : Measurable a) (hn : ∀ y, 0 ≤ a y) (h₀ : 0 < ∫ y, a y ∂η)
    (hm : ∀ᶠ N in atTop, Measurable (A N) ∧ ∀ y, 0 ≤ A N y)
    (h : ∀ s, Tendsto (fun N => ∫ y, (A N y:ℂ) * phase (s*p y) ∂η) atTop
      (𝓝 (∫ y, (a y:ℂ) * phase (s*p y) ∂η))) (g : ℝ →ᵇ ℝ) :
    Tendsto (fun N => ∫ y, A N y * g (p y) ∂η) atTop (𝓝 (∫ y, a y * g (p y) ∂η)) := by
  have hv : 0 < (tilt η p a).real univ := by
    have he := test_tilt η hp ha hn (1 : ℝ →ᵇ ℝ)
    change (∫ _k, (1:ℝ) ∂tilt η p a) = ∫ y, a y * 1 ∂η at he
    simp only [integral_const,smul_eq_mul,mul_one] at he
    rwa [he]
  have ht (s : ℝ) : Tendsto (fun N => charFun (tilt η p (A N)) s) atTop
      (𝓝 (charFun (tilt η p a) s)) := by
    rw [char_tilt η hp ha hn]
    refine (h s).congr' ?_
    filter_upwards [hm] with N hN
    exact (char_tilt η hp hN.1 hN.2 s).symm
  rw [← test_tilt η hp ha hn]
  refine (levy hv ht g).congr' ?_
  filter_upwards [hm] with N hN
  exact test_tilt η hp hN.1 hN.2 g

end Weak

end Kpz.Profile.UniformColour.Certificate.Clock


