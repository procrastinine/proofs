module

public import Quench.Thermal.Gaussian

/-!
# Exponential moments forced by an analytic characteristic function

Evaluating the smoothed identity at imaginary arguments bounds a
positive Laplace integral uniformly in the Gaussian cutoff. Fatou's
lemma removes the cutoff. The proof applies to every measurable real
frequency on a finite positive measure space.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped Real ENNReal

namespace Quench.Thermal

def attenuated (b a y : ℝ) := Real.exp (-(y^2)/(4*b) - y*a)

theorem regularized_imaginary (b a y : ℝ) :
    regularized b (a*I) y = ↑(attenuated b a y) := by
  rw [regularized,← Complex.exp_add,attenuated,ofReal_exp]
  push_cast
  congr 1
  rw [mul_mul_mul_comm (y:ℂ) I (a:ℂ) I,I_mul_I]
  ring

theorem attenuated_limit (a y : ℝ) :
    Tendsto (fun n : ℕ => attenuated (n+1) a y) atTop (𝓝 (Real.exp (-(y*a)))) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  have hh := (tendsto_const_nhds (x := -(y^2))).div_atTop
    (ht.const_mul_atTop (show (0:ℝ) < 4 by norm_num))
  simpa only [attenuated,zero_sub] using (hh.sub_const (y*a)).rexp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {p : Ω → ℝ} {F : ℂ → ℂ} {d b a M : ℝ}

theorem CharacteristicStrip.attenuated_bound (h : CharacteristicStrip μ p F d)
    (ha : |a| < d) (hb : 0 < b) (hm : ∀ z : ℂ, |z.im| ≤ |a| → ‖F z‖ ≤ M) :
    (∫ ω, attenuated b a (p ω) ∂μ) ≤ M := by
  have hh : ‖average b F (a*I)‖ ≤ Real.sqrt (π/b) * M := by
    rw [← gaussian_int,← integral_mul_const]
    refine norm_integral_le_of_norm_le ((gaussian_integrable hb).mul_const M)
      (ae_of_all _ fun t => ?_)
    rw [norm_mul,norm_real,Real.norm_of_nonneg (show 0 ≤ gaussian b t from (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left (hm _ (by simp)) (Real.exp_pos _).le
  rw [h.average_eq hb (by simpa using ha : |((a:ℂ)*I).im| < d),norm_mul,norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hh
  simp only [regularized_imaginary,integral_complex_ofReal,norm_real,Real.norm_eq_abs] at hh
  have hp : 0 < Real.sqrt (π/b) := by positivity
  exact (le_abs_self _).trans (le_of_mul_le_mul_left hh hp)

theorem CharacteristicStrip.one_sided (h : CharacteristicStrip μ p F d)
    (ha : |a| ∈ Ioo 0 d) : Integrable (fun ω => Real.exp (-(p ω*a))) μ := by
  obtain ⟨M,_,hm⟩ := h.bound _ ha
  let g (n : ℕ) (ω : Ω) := attenuated (n+1) a (p ω)
  have hp := h.frequency
  have hn (n : ℕ) : 0 ≤ᵐ[μ] g n := ae_of_all _ fun _ => (Real.exp_pos _).le
  have hi (n : ℕ) : Integrable (g n) μ := by
    have he := (regularized_integrable (μ := μ) hp
      (show 0 < (n:ℝ)+1 by positivity) (a*I)).norm
    refine he.congr (ae_of_all _ fun ω => ?_)
    dsimp only [g]
    rw [regularized_imaginary,norm_real,Real.norm_of_nonneg (by unfold attenuated;positivity)]
  have hb (n : ℕ) : (∫⁻ ω, ENNReal.ofReal (g n ω) ∂μ) ≤ ENNReal.ofReal M := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (hn n)]
    exact ENNReal.ofReal_le_ofReal (h.attenuated_bound ha.2 (by positivity) hm)
  have hl := lintegral_liminf_le (μ := μ) (u := atTop)
    (f := fun n ω => ENNReal.ofReal (g n ω)) (fun _ => by unfold g attenuated;fun_prop)
  have ht (ω) : liminf (fun n => ENNReal.ofReal (g n ω)) atTop =
      ENNReal.ofReal (Real.exp (-(p ω*a))) :=
    (ENNReal.tendsto_ofReal (attenuated_limit _ _)).liminf_eq
  simp only [ht] at hl
  refine ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal
    (ae_of_all _ fun _ => (Real.exp_pos _).le)).mpr ?_⟩
  refine hl.trans_lt ((liminf_le_liminf (u := fun _ => ENNReal.ofReal M)
    (.of_forall hb)).trans_lt ?_)
  rw [liminf_const]
  exact ENNReal.ofReal_lt_top

theorem CharacteristicStrip.moment (h : CharacteristicStrip μ p F d) (ha : a ∈ Ioo 0 d) :
    Integrable (fun ω => Real.exp (a * |p ω|)) μ := by
  have hp := h.frequency
  have h₁ := h.one_sided (a := a) (by simpa only [abs_of_pos ha.1] using ha)
  have h₂ := h.one_sided (a := -a) (by simpa only [abs_neg,abs_of_pos ha.1] using ha)
  refine (h₁.add h₂).mono' (by fun_prop) (ae_of_all _ fun ω => ?_)
  simp only [Real.norm_of_nonneg (Real.exp_pos _).le,Pi.add_apply]
  rcases le_total (p ω) 0 with hs|hs
  · rw [abs_of_nonpos hs,mul_neg,mul_comm a]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonneg hs,mul_neg,neg_neg,mul_comm a]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

end Quench.Thermal
end
