module

public import Kpz.Profile.WavePainleveEvolutionDistribution

/-!
# The centered auxiliary moments and the spin observable

The first moment vanishes exactly. The second is the unweighted
reference height, with its physical factor of twice the time scale
to the power two thirds. The same change of variables expresses
the spin observable as an average of the squared scalar solution.
-/

@[expose] public section

noncomputable section

open Set Real Filter MeasureTheory

namespace Kpz.Profile.Painleve.Evolution

variable (T : Tilt) {t : ℝ} (ht : 0 < t) (x : ℝ)

private lemma edge_first (b : ℝ) :
    Integrable (fun z => z) (Schur.edgeLaw T b : Measure ℝ) := by
  simpa only [pow_one] using Schur.edge_integrable T b 1

include ht

theorem rho_test {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ r, f r * rho T t x r) =
      ∫ z, f (a t * (z-(y t x)^2)) ∂(Schur.edgeLaw T (y t x) : Measure ℝ) := by
  rw [← integral_map (φ:=fun z => a t * (z-(y t x)^2))
      (by fun_prop) hf.aestronglyMeasurable, rho_law T ht x,
    integral_withDensity_eq_integral_toReal_smul
      (rho_continuous T x t).measurable.ennreal_ofReal
      (.of_forall (fun _ => ENNReal.ofReal_lt_top)) f]
  simp only [smul_eq_mul,ENNReal.toReal_ofReal (rho_nonneg T ht x _),mul_comm]

theorem rho_integrable {f : ℝ → ℝ} (hf : Measurable f) :
    Integrable (fun r => f r * rho T t x r) ↔
      Integrable (fun z => f (a t * (z-(y t x)^2)))
        (Schur.edgeLaw T (y t x) : Measure ℝ) := by
  change _ ↔ Integrable (f ∘ (fun z => a t * (z-(y t x)^2))) _
  rw [← integrable_map_measure (f:=fun z => a t * (z-(y t x)^2))
      hf.aestronglyMeasurable (by fun_prop),rho_law T ht x,
    integrable_withDensity_iff (rho_continuous T x t).measurable.ennreal_ofReal
      (.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (rho_nonneg T ht x _)]

theorem rho_mean : Integrable (fun r => r * rho T t x r) ∧
    (∫ r, r * rho T t x r) = 0 := by
  have hm : Measurable (fun z : ℝ => z) := measurable_id
  rw [rho_integrable T ht x hm,rho_test T ht x hm]
  refine ⟨((edge_first T _).sub (integrable_const _)).const_mul _,?_⟩
  rw [integral_const_mul,integral_sub (edge_first T _) (integrable_const _),
    Schur.edge_mean,integral_const]
  simp

theorem rho_variance : Integrable (fun r => r^2 * rho T t x r) ∧
    (∫ r, r^2 * rho T t x r) =
      2*(a t)^2 * ∫ z, T.G |y t x| z - max (z-(y t x)^2) 0 := by
  have hm : Measurable (fun r : ℝ => r^2) := by fun_prop
  rw [rho_integrable T ht x hm,rho_test T ht x hm]
  simp only [mul_pow]
  constructor
  · have h₁ := (edge_first T (y t x)).const_mul (2*(y t x)^2)
    have h₂ := Schur.edge_integrable T (y t x) 2
    apply Integrable.const_mul
    refine ((h₂.sub h₁).add (integrable_const ((y t x)^4))).congr ?_
    exact .of_forall (fun z => by simp only [Pi.add_apply,Pi.sub_apply]; ring)
  rw [integral_const_mul,Schur.centered_second]
  ring

theorem variance_height :
    ReferenceIntegral 0 |y t x| ((∫ r, r^2 * rho T t x r) / (2*(a t)^2)) := by
  have ha := a_pos ht
  rw [(rho_variance T ht x).2,mul_div_cancel_left₀ _ (by positivity)]
  exact (Schur.excess_height T _).2

omit ht in
private lemma continuous_Q (t : ℝ) : Continuous (Q T t x) := by
  have hq : Continuous T.q :=
    continuous_iff_continuousAt.mpr fun z => (T.scalar.first z).continuousAt
  unfold Q s
  fun_prop

theorem spin_readout :
    Integrable (fun r => Q T t x r * rho T t x r) ∧
    (∫ r, Q T t x r * rho T t x r) =
      (∫ z, T.q z^2 ∂(Schur.edgeLaw T (y t x) : Measure ℝ)) / (a t)^2 := by
  have ha := a_pos ht
  have hq : Continuous T.q :=
    continuous_iff_continuousAt.mpr fun z => (T.scalar.first z).continuousAt
  have he (z : ℝ) : Q T t x (a t * (z-(y t x)^2)) = T.q z^2 / (a t)^2 := by
    rw [Q,s,mul_div_cancel_left₀ _ ha.ne',sub_add_cancel]
  rw [rho_integrable T ht x (continuous_Q T x t).measurable,
    rho_test T ht x (continuous_Q T x t).measurable]
  simp only [he,integral_div,and_true]
  apply Integrable.div_const
  refine ((edge_first T _).abs.add (integrable_const 11)).mono'
    (hq.pow 2).aestronglyMeasurable (.of_forall fun z => ?_)
  simp only [Pi.add_apply,norm_of_nonneg (sq_nonneg _)]
  linarith only [T.scalar.growth z,sq_nonneg (T.q z)]

end Kpz.Profile.Painleve.Evolution
