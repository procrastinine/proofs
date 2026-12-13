module

public import Quench.Thermal.ConeScale
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Spatial harmonics at the two ends of the thermal time axis

For any momentum that varies with time, it is the product of momentum
and delay that appears in the rescaled integral. We allow that product
to converge to any finite real number.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Real
namespace Quench.Thermal

variable {x u v r t T κ b y : ℝ}


def coneTransform (g : ℝ → ℝ) (b : ℝ) :=
  ∫ v in Ioo (-1:ℝ) 1, cos (b*v) * g v

theorem transform_zero (hx : x < 1) : coneTransform (coneWeight x) 0 = coneBeta x := by
  simp [coneTransform,coneWeight_integral hx]

theorem transform_flat (b : ℝ) :
    coneTransform (fun _ => 1) b = 2*sinc b := by
  simp only [coneTransform,mul_one,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1)]
  by_cases hb : b = 0
  · simp [hb];ring
  rw [sinc_of_ne_zero hb,intervalIntegral.integral_comp_mul_left cos hb,integral_cos,
    mul_one,mul_neg_one,sin_neg,smul_eq_mul]
  ring

theorem short_majorant (hx : 0 < x) (hu : 0 < u) (b : ℝ) (hv : v ∈ Ioo (-1:ℝ) 1) :
    ‖cos (b*v) * coneShort x u v‖ ≤ coneWeight x v := by
  rw [norm_mul,norm_of_nonneg (short_pos x hu hv).le]
  exact (mul_le_of_le_one_left (short_pos x hu hv).le (abs_cos_le_one _)).trans
    (short_bound hx hu hv)

theorem long_majorant (hx : 0 < x) (hu : 1 ≤ u) (b : ℝ) (hv : v ∈ Ioo (-1:ℝ) 1) :
    ‖cos (b*v) * coneLong x u v‖ ≤ exp x * coneWeight x v := by
  have hp := (long_pos x (zero_lt_one.trans_le hu) hv).le
  rw [norm_mul,norm_of_nonneg hp]
  exact (mul_le_of_le_one_left hp (abs_cos_le_one _)).trans (long_bound hx hu hv)

theorem short_transform_bound (hx : 0 < x) (hx' : x < 1) (hu : 0 < u) (b : ℝ) :
    ‖coneTransform (coneShort x u) b‖ ≤ coneBeta x := by
  rw [← coneWeight_integral hx']
  exact norm_integral_le_of_norm_le (coneWeight_integrable hx')
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ hv => short_majorant hx hu b hv)

theorem long_transform_bound (hx : 0 < x) (hx' : x < 1) (hu : 1 ≤ u) (b : ℝ) :
    ‖coneTransform (coneLong x u) b‖ ≤ exp x * coneBeta x := by
  rw [← coneWeight_integral hx',← integral_const_mul]
  exact norm_integral_le_of_norm_le ((coneWeight_integrable hx').const_mul _)
    ((ae_restrict_mem measurableSet_Ioo).mono fun _ hv => long_majorant hx hu b hv)

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {U B : ι → ℝ}

theorem short_transform (hx : 0 < x) (hx' : x < 1) (hu : Tendsto U l (𝓝[>] 0))
    (hb : Tendsto B l (𝓝 b)) :
    Tendsto (fun i => coneTransform (coneShort x (U i)) (B i)) l
      (𝓝 (coneTransform (coneWeight x) b)) := by
  refine tendsto_integral_filter_of_dominated_convergence (coneWeight x)
    (.of_forall fun i => by unfold coneShort; fun_prop) ?_ (coneWeight_integrable hx') ?_
  · filter_upwards [hu.eventually self_mem_nhdsWithin] with i hi
    exact (ae_restrict_mem measurableSet_Ioo).mono fun v hv =>
      short_majorant hx hi _ hv
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
  exact ((continuous_cos.tendsto _).comp (hb.mul_const v)).mul ((short_limit x hv).comp hu)

theorem long_transform (hx : 0 < x) (hx' : x < 1) (hu : Tendsto U l atTop)
    (hb : Tendsto B l (𝓝 b)) :
    Tendsto (fun i => coneTransform (coneLong x (U i)) (B i)) l (𝓝 (2*sinc b)) := by
  rw [← transform_flat]
  refine tendsto_integral_filter_of_dominated_convergence (fun v => exp x * coneWeight x v)
    (.of_forall fun i => by unfold coneLong; fun_prop) ?_
    ((coneWeight_integrable hx').const_mul _) ?_
  · filter_upwards [hu.eventually (eventually_ge_atTop 1)] with i hi
    exact (ae_restrict_mem measurableSet_Ioo).mono fun v hv => long_majorant hx hi _ hv
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with v hv
  exact ((continuous_cos.tendsto _).comp (hb.mul_const v)).mul ((long_limit x hv).comp hu)

theorem short_transform_pos (hx : 0 < x) (hx' : x < 1) (hu : 0 < u) :
    0 < coneTransform (coneShort x u) 0 := by
  have hi : IntegrableOn (fun v => cos (0*v)*coneShort x u v) (Ioo (-1:ℝ) 1) :=
    (coneWeight_integrable hx').mono' (by unfold coneShort; fun_prop)
      ((ae_restrict_mem measurableSet_Ioo).mono fun _ hv => short_majorant hx hu 0 hv)
  simp only [coneTransform,zero_mul,cos_zero,one_mul] at hi ⊢
  have hn : (-1:ℝ) < 1 := by norm_num
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hn.le]
  exact intervalIntegral.intervalIntegral_pos_of_pos_on
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hn.le).mpr hi)
    (fun _ hv => short_pos x hu hv) hn

end Quench.Thermal
end
