module

public import Kpz.Profile.WavePainleveEvolutionSpace

/-!
# Distribution function in physical coordinates

At a fixed time and position the auxiliary law is the centered
Schur law, scaled by the cube root of time. Its density is the
derivative of the explicit solution of the evolution equation.
-/

@[expose] public section

noncomputable section

open Set Real Filter MeasureTheory
open scoped Topology

namespace Kpz.Profile.Painleve.Evolution

variable (T : Tilt) {t : ℝ} (ht : 0 < t) (x r : ℝ)

theorem U_pos (t : ℝ) : 0 < U T t x r :=
  (T.pair (abs_nonneg _)).product_pos T.scalar _

theorem U_le (t : ℝ) : U T t x r ≤ 1 :=
  (T.pair (abs_nonneg _)).unit T.scalar _

theorem rho_continuous (t : ℝ) : Continuous (rho T t x) :=
  ((p_joint T).comp (continuous_const.prodMk
    ((continuous_id.div_const (a t)).add continuous_const))).div_const _

include ht

theorem rho_nonneg : 0 ≤ rho T t x r :=
  div_nonneg (mul_nonneg (T.scalar.positive _).le (by positivity)) (a_pos ht).le

theorem s_left : Tendsto (s t x) atBot atBot :=
  tendsto_atBot_add_const_right _ _ (tendsto_id.atBot_div_const (a_pos ht))

theorem s_right : Tendsto (s t x) atTop atTop :=
  tendsto_atTop_add_const_right _ _ (tendsto_id.atTop_div_const (a_pos ht))

theorem U_left : Tendsto (U T t x) atBot (𝓝 0) :=
  (Schur.distribution_left T _).comp (s_left ht x)

theorem U_right : Tendsto (U T t x) atTop (𝓝 1) :=
  (Schur.distribution_right T _).comp (s_right ht x)

theorem U_monotone : Monotone (U T t x) :=
  fun _ _ h => growing h fun z _ => ⟨_,U_auxiliary T x z t,rho_nonneg T ht x z⟩

theorem g_pos : 0 < g T t x r := by
  have hm : StrictMono (g T t x) :=
    strictMono_of_deriv_pos (fun z => (g_auxiliary T ht x z).deriv.symm ▸ U_pos T x z t)
  have hp := T.pair (abs_nonneg (y t x))
  exact lt_of_le_of_lt (mul_nonneg (a_pos ht).le ((T.cumulative (abs_nonneg _)).nonneg hp _))
    (hm (sub_lt_self r zero_lt_one))

theorem rho_mass : Integrable (rho T t x) ∧ (∫ r, rho T t x r) = 1 :=
  Schur.derivative_mass (rho_continuous T x t) (rho_nonneg T ht x)
    (fun z => U_auxiliary T x z t) (U_left T ht x) (U_right T ht x)

theorem U_integral : (∫ z in Iic r, rho T t x z) = U T t x r := by
  rw [integral_Iic_of_hasDerivAt_of_tendsto
    (U_auxiliary T x r t).continuousAt.continuousWithinAt
    (fun z _ => U_auxiliary T x z t) (rho_mass T ht x).1.integrableOn
    (U_left T ht x),sub_zero]

theorem rho_law :
    (Schur.edgeLaw T (y t x) : Measure ℝ).map (fun z => a t * (z-(y t x)^2)) =
      volume.withDensity (fun z => ENNReal.ofReal (rho T t x z)) := by
  apply Measure.ext_of_Iic
  intro b
  have he : (fun z => a t * (z-(y t x)^2)) ⁻¹' Iic b = Iic (s t x b) := by
    ext z
    simp only [mem_preimage,mem_Iic,s,← le_div_iff₀' (a_pos ht),sub_le_iff_le_add]
  rw [Measure.map_apply (by fun_prop) measurableSet_Iic,he,← ProbabilityTheory.ofReal_cdf,
    Schur.edge_cdf,withDensity_apply _ measurableSet_Iic,
    ← ofReal_integral_eq_lintegral_ofReal (rho_mass T ht x).1.integrableOn
      (.of_forall (rho_nonneg T ht x)),U_integral T ht]
  rfl

end Kpz.Profile.Painleve.Evolution
