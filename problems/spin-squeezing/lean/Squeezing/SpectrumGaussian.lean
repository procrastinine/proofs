module

public import Squeezing.SpectrumFourier
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.Probability.Distributions.Gaussian.Real

@[expose] public section

/-!
# Weak convergence of the conserved charge at saturation
-/

noncomputable section
namespace Squeezing.RotationSpectrum
open Filter
open scoped Topology

open MeasureTheory ProbabilityTheory

variable {r ε : ℝ}

/-- The centered normal distribution of variance 1 / r. -/
def normal (r : ℝ) : ProbabilityMeasure ℝ :=
  ⟨gaussianReal 0 (Real.toNNReal (1/r)),inferInstance⟩

theorem normal_char (hr : 0 < r) (t : ℝ) :
    charFun ((normal r : ProbabilityMeasure ℝ) : Measure ℝ) t =
      (Real.exp (-(t^2)/(2*r)) : ℂ) := by
  change charFun (gaussianReal 0 (Real.toNNReal (1/r))) t = _
  rw [charFun_gaussianReal,Real.coe_toNNReal _ (by positivity),Complex.ofReal_exp]
  push_cast
  congr 1
  ring

/-- A discrete law on arbitrary states, with the variable given by X. -/
def empirical {ι E : Type} [Fintype ι] [MeasurableSpace E] (p : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (X : ι → E) : ProbabilityMeasure E := by
  refine ⟨∑ i, ENNReal.ofReal (p i) • Measure.dirac (X i),?_⟩
  constructor
  rw [sum_apply]
  simp only [smul_apply,Measure.dirac_apply_of_mem (Set.mem_univ _),smul_eq_mul,mul_one]
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => hp i),hs,ENNReal.ofReal_one]

theorem empirical_integral {ι E : Type} [Fintype ι] [MeasurableSpace E]
    [MeasurableSingletonClass E] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (X : ι → E) (f : E → ℂ) :
    (∫ x, f x ∂(empirical p hp hs X : Measure E)) = ∑ i, (p i:ℂ)*f (X i) := by
  change (∫ x, f x ∂(∑ i, ENNReal.ofReal (p i) • Measure.dirac (X i))) = _
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure,ENNReal.toReal_ofReal (hp i),integral_dirac,
      Complex.real_smul]
  · intro i _
    exact (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top

namespace Gibbs

variable (g : Gibbs r ε)

def chargeLaw : ProbabilityMeasure ℝ := empirical g.p g.prob g.sum g.q

theorem charge_char (t : ℝ) :
    charFun (g.chargeLaw : Measure ℝ) t = (g.mean (fun q => Real.cos (t*q)) : ℂ) +
      (g.mean (fun q => Real.sin (t*q)) : ℂ) * Complex.I := by
  rw [charFun_apply_real,chargeLaw,empirical_integral,mean,mean,Complex.ofReal_sum,
    Complex.ofReal_sum,Finset.sum_mul,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.ofReal_mul,Complex.exp_ofReal_mul_I]
  push_cast
  ring

end Gibbs

variable {d : Scale} {g : ∀ n, Gibbs r (d.step n)}

theorem Ordered.charge_limit (h : Ordered d g) (hl : Line (fun n => (g n).law)) :
    Tendsto (fun n => (g n).chargeLaw) atTop (𝓝 (normal r)) := by
  apply ProbabilityMeasure.tendsto_of_tendsto_charFun
  intro t
  obtain ⟨hc,hs⟩ := h.gaussian hl t
  rw [normal_char (g 0).scale]
  simp only [Gibbs.charge_char]
  simpa using hc.ofReal.add (hs.ofReal.mul_const Complex.I)

end Squeezing.RotationSpectrum
