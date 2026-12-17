import Kpz.ThermalTransport.Evolution

/-!
# Weak continuity at all momenta

To apply the probability version of Lévy's theorem to finite measures
whose masses can vanish, add a unit atom at zero before normalizing.
After taking the limit we recover the original integrals by subtracting
the contribution of that atom.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Kpz.ThermalTransport

/-- Weak continuity for a family of finite measures with variable mass. -/
theorem weak_of_charFun {μ : ℝ → Measure ℝ} [∀ k, IsFiniteMeasure (μ k)]
    (hc : ∀ t, Continuous fun k => charFun (μ k) t) :
    ThermalCurrent.Weak μ := by
  let M (k : ℝ) := (μ k).real univ + 1
  have hp (k : ℝ) : 0 < M k := add_pos_of_nonneg_of_pos measureReal_nonneg one_pos
  have hM : Continuous M := by
    simpa only [charFun_zero,Complex.ofReal_re,Function.comp_def,M] using
      (Complex.continuous_re.comp (hc 0)).fun_add (continuous_const (y := (1:ℝ)))
  let ν (k : ℝ) := ENNReal.ofReal ((M k)⁻¹) • (μ k + Measure.dirac 0)
  have hν (k : ℝ) : IsProbabilityMeasure (ν k) := by
    constructor
    unfold ν
    rw [smul_apply,smul_eq_mul,
      add_apply,measure_univ (μ := Measure.dirac (0:ℝ)), ENNReal.ofReal_inv_of_pos (hp k)]
    have h : ENNReal.ofReal (M k) = μ k univ + 1 := by
      unfold M
      rw [ENNReal.ofReal_add measureReal_nonneg one_pos.le,
        ofReal_measureReal,ENNReal.ofReal_one]
    rw [← h,ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr (hp k))
      ENNReal.ofReal_ne_top]
  let P : ℝ → ProbabilityMeasure ℝ := fun k => ⟨ν k,hν k⟩
  have hP : Continuous P := by
    apply Fibre.continuous_probMeasure_of_charFun
    intro t
    change Continuous fun k => charFun (ν k) t
    have hf (k : ℝ) : charFun (ν k) t =
        ((M k)⁻¹ : ℝ) * (charFun (μ k) t + charFun (Measure.dirac (0:ℝ)) t) := by
      unfold ν
      rw [Fibre.charFun_smul',ENNReal.toReal_ofReal (inv_nonneg.mpr (hp k).le),
        Fibre.charFun_add_measure]
    simp_rw [hf]
    exact (Complex.continuous_ofReal.comp (hM.inv₀ fun k => (hp k).ne')).mul
      ((hc t).add continuous_const)
  intro f
  have h := (hM.mul (ProbabilityMeasure.continuous_iff_forall_continuous_integral.mp hP f)).sub
    (continuous_const (y := f 0))
  refine h.congr fun k => ?_
  change M k * (∫ x, f x ∂ν k) - f 0 = _
  unfold ν
  rw [integral_smul_measure,ENNReal.toReal_ofReal (inv_nonneg.mpr (hp k).le), smul_eq_mul,
    integral_add_measure (f.integrable _) (f.integrable _),integral_dirac,
    mul_inv_cancel_left₀ (hp k).ne',add_sub_cancel_right]

namespace Equilibrium

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : Equilibrium H) {v : H}

theorem weak (hv : v ∈ E.core) : ThermalCurrent.Weak (E.μ v) := by
  apply weak_of_charFun
  intro t
  simp_rw [E.transform hv]
  exact E.continuous_phi hv hv t

end Equilibrium
end Kpz.ThermalTransport
