import Mathlib.MeasureTheory.Measure.LevyConvergence

/-!
# Lévy convergence for finite measures

When the limiting measure has positive mass, we can normalize and use
the probability version of Lévy's theorem. If its mass is zero, testing
the characteristic function at zero already gives weak convergence.
-/

noncomputable section

open Filter Topology MeasureTheory
open scoped BoundedContinuousFunction

namespace Kpz.Transport

theorem tendsto_finite_of_charFun {P : ℕ → FiniteMeasure ℝ} {Q : FiniteMeasure ℝ}
    (h : ∀ s, Tendsto (fun n => charFun (P n : Measure ℝ) s) atTop
      (𝓝 (charFun (Q : Measure ℝ) s))) : Tendsto P atTop (𝓝 Q) := by
  have hchar : ∀ (R : FiniteMeasure ℝ) (s : ℝ),
      charFun (R : Measure ℝ) s = ((R.mass : ℝ) : ℂ) * charFun (R.normalize : Measure ℝ) s := fun R s => by
    conv_lhs => rw [R.self_eq_mass_smul_normalize]
    rw [charFun_apply_real, charFun_apply_real, FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure]
    rfl
  have hone : ∀ R : FiniteMeasure ℝ, charFun (R : Measure ℝ) 0 = ((R.mass : ℝ) : ℂ) := fun R => by
    rw [hchar, charFun_zero]; simp
  have hm : Tendsto (fun n => ((P n).mass : ℝ)) atTop (𝓝 (Q.mass : ℝ)) := by
    have h1 : Tendsto (fun n => (((P n).mass : ℝ) : ℂ)) atTop (𝓝 ((Q.mass : ℝ) : ℂ)) := by
      rw [← hone Q]
      exact (h 0).congr fun n => hone (P n)
    exact (Complex.continuous_re.tendsto _).comp h1
  have hn : Tendsto (fun n => (P n).mass) atTop (𝓝 Q.mass) := NNReal.tendsto_coe.mp hm
  by_cases hQ : Q = 0
  · rw [hQ] at hn ⊢
    exact FiniteMeasure.tendsto_zero_of_tendsto_zero_mass (by simpa using hn)
  have hQm : Q.mass ≠ 0 := (FiniteMeasure.mass_ne_zero_iff Q).2 hQ
  have hQm' : (0 : ℝ) < Q.mass := by positivity
  have hw : Tendsto (fun n => (P n).normalize) atTop (𝓝 Q.normalize) := by
    apply ProbabilityMeasure.tendsto_of_tendsto_charFun
    intro s
    have h1 := (((Complex.continuous_ofReal.tendsto _).comp hm).inv₀
      (Complex.ofReal_ne_zero.2 hQm'.ne')).mul (h s)
    have e : charFun (Q.normalize : Measure ℝ) s = ((Q.mass : ℝ) : ℂ)⁻¹ * charFun (Q : Measure ℝ) s := by
      rw [show charFun (Q : Measure ℝ) s = _ from hchar Q s, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 hQm'.ne')]
    rw [e]
    refine h1.congr' ?_
    filter_upwards [hm.eventually (lt_mem_nhds hQm')] with n hn
    simp only [Function.comp_apply]
    rw [show charFun (P n : Measure ℝ) s = _ from hchar (P n) s, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 hn.ne')]
  exact (FiniteMeasure.tendsto_normalize_iff_tendsto hQ).mp ⟨hw,hn⟩

theorem tendsto_integral_of_charFun {ρ : ℕ → Measure ℝ} [∀ n, IsFiniteMeasure (ρ n)]
    {σ : Measure ℝ} [IsFiniteMeasure σ]
    (h : ∀ s, Tendsto (fun n => charFun (ρ n) s) atTop (𝓝 (charFun σ s)))
    (f : ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, f x ∂ρ n) atTop (𝓝 (∫ x, f x ∂σ)) :=
  FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp
    (tendsto_finite_of_charFun (P:=fun n => ⟨ρ n,inferInstance⟩) (Q:=⟨σ,inferInstance⟩) h) f

end Kpz.Transport
