module

public import Quench.Thermal.Characteristic

/-!
# Independence of the two null frequencies

On normalizing the midpoint measurement, E+p and E−p are independent
copies of the same real random variable. Conversely that product law
determines the full midpoint measurement, including its normalization.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology Complex
open scoped Real ENNReal

namespace Quench.Thermal

def nullPair (q : Lab) : Lab := (q.2 + q.1,q.2 - q.1)

def nullScale (x : ℝ) := (4:ℝ)^x * intensity x

def nullDistribution (ν : Measure Lab) (x : ℝ) : Measure Lab :=
  ENNReal.ofReal (nullScale x) • ν.map nullPair

def NullProduct (ν : Measure Lab) (x : ℝ) : Prop :=
  ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
    (∀ t : ℝ, (∫ y, exp (↑(t*y)*I) ∂μ) = ↑((Real.cosh t) ^ (-x))) ∧
    nullDistribution ν x = μ.prod μ

variable {ν η : Measure Lab} {x : ℝ}

theorem jointFourier_ext [IsFiniteMeasure ν] [IsFiniteMeasure η]
    (h : ∀ r t, jointFourier ν r t = jointFourier η r t) : ν = η := by
  apply Measure.ext_of_charFunDual
  ext1 L
  have he (q : Lab) : L q = L (1,0) * q.1 + L (0,1) * q.2 := by
    calc
      _ = L (q.1 • ((1,0) : Lab) + q.2 • ((0,1) : Lab)) := by simp
      _ = _ := by rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul];ring
  have hf : (fun q => exp (↑(L q)*I)) =
      (fun q : Lab => exp (↑(L (1,0)*q.1 + L (0,1)*q.2)*I)) := by
    funext q
    rw [he q]
  rw [charFunDual_apply,charFunDual_apply,hf]
  exact h _ _

theorem nullScale_pos (hx : 0 < x) (hx' : x < 1) : 0 < nullScale x :=
  mul_pos (by positivity) (intensity_pos hx hx')

theorem nullDistribution_finite [IsFiniteMeasure ν] (x : ℝ) :
    IsFiniteMeasure (nullDistribution ν x) := by
  constructor
  unfold nullDistribution
  rw [smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem nullDistribution_fourier (ν : Measure Lab) (hx : 0 < x) (hx' : x < 1) (u v : ℝ) :
    jointFourier (nullDistribution ν x) u v =
      (nullScale x:ℂ) * jointFourier ν (u-v) (u+v) := by
  unfold jointFourier nullDistribution
  rw [integral_smul_measure,ENNReal.toReal_ofReal (nullScale_pos hx hx').le,real_smul,
    integral_map (by unfold nullPair;fun_prop) (by fun_prop)]
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun q => ?_
  have he : u*(nullPair q).1+v*(nullPair q).2 = (u-v)*q.1+(u+v)*q.2 := by
    unfold nullPair
    ring
  simp only [he]

theorem nullProduct_fourier (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (he : ∀ t : ℝ, (∫ y, exp (↑(t*y)*I) ∂μ) = ↑((Real.cosh t) ^ (-x))) (u v : ℝ) :
    jointFourier (μ.prod μ) u v = ↑(Real.cosh u ^ (-x)) * ↑(Real.cosh v ^ (-x)) := by
  rw [← he,← he,← integral_prod_mul]
  simp only [jointFourier,ofReal_add,add_mul,Complex.exp_add]

theorem nullProduct_iff [IsFiniteMeasure ν] (x : ℝ) :
    NullProduct ν x ↔ ∀ u v, jointFourier (nullDistribution ν x) u v =
      ↑(Real.cosh u ^ (-x)) * ↑(Real.cosh v ^ (-x)) := by
  refine ⟨fun ⟨μ,hp,he,hm⟩ u v => ?_,fun hf => ?_⟩
  · rw [hm]
    exact nullProduct_fourier μ he u v
  have _ : IsFiniteMeasure (nullDistribution ν x) := nullDistribution_finite x
  let μ := (nullDistribution ν x).map Prod.fst
  have he (t : ℝ) : (∫ y, exp (↑(t*y)*I) ∂μ) = ↑((Real.cosh t) ^ (-x)) := by
    unfold μ
    rw [integral_map measurable_fst.aemeasurable (by fun_prop)]
    simpa [jointFourier] using hf t 0
  have hp : IsProbabilityMeasure μ := by
    constructor
    have hu := he 0
    simpa [integral_const,real_smul,Measure.real_def,ENNReal.toReal_eq_one_iff] using hu
  exact ⟨μ,hp,he,jointFourier_ext (fun u v => (hf u v).trans (nullProduct_fourier μ he u v).symm)⟩

theorem fourier_factor (hx : 0 < x) (hx' : x < 1) (u v : ℝ) :
    (nullScale x:ℂ) *
      ↑((2*(Real.cosh (u-v) + Real.cosh (u+v))) ^ (-x) / intensity x) =
      ↑(Real.cosh u ^ (-x)) * ↑(Real.cosh v ^ (-x)) := by
  have he : 2*(Real.cosh (u-v) + Real.cosh (u+v)) = 4*(Real.cosh u * Real.cosh v) := by
    rw [Real.cosh_sub,Real.cosh_add]
    ring
  rw [he,← ofReal_mul,← ofReal_mul,ofReal_inj,nullScale,
    Real.mul_rpow (by norm_num) (mul_pos (Real.cosh_pos _) (Real.cosh_pos _)).le,
    Real.mul_rpow (Real.cosh_pos _).le (Real.cosh_pos _).le,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 4)]
  have h₁ := (intensity_pos hx hx').ne'
  have h₂ : (4:ℝ)^x ≠ 0 := by positivity
  field_simp

theorem nullProduct_joint [IsFiniteMeasure ν] (hx : 0 < x) (hx' : x < 1) :
    NullProduct ν x ↔ ∀ r t, jointFourier ν r t =
      ↑((2*(Real.cosh r + Real.cosh t)) ^ (-x) / intensity x) := by
  rw [nullProduct_iff]
  refine ⟨fun he r t => ?_,fun he u v => ?_⟩
  · have hh := he ((r+t)/2) ((t-r)/2)
    rw [nullDistribution_fourier ν hx hx',← fourier_factor hx hx',
      show (r+t)/2 - (t-r)/2 = r by ring,show (r+t)/2 + (t-r)/2 = t by ring] at hh
    exact mul_left_cancel₀ (ofReal_ne_zero.mpr (nullScale_pos hx hx').ne') hh
  · rw [nullDistribution_fourier ν hx hx',he,fourier_factor hx hx']

theorem NullProduct.unique [IsFiniteMeasure ν] [IsFiniteMeasure η]
    (h : NullProduct ν x) (h' : NullProduct η x) (hx : 0 < x) (hx' : x < 1) : ν = η :=
  jointFourier_ext fun r t => ((nullProduct_joint hx hx').mp h r t).trans
    ((nullProduct_joint hx hx').mp h' r t).symm

theorem NullProduct.midpoint (h : NullProduct ν x) (ht : ExponentialMoments ν Prod.snd)
    (hx : 0 < x) (hx' : x < 1) (r : ℝ) {θ : ℝ} (hθ : θ ∈ Ioo 0 (2*π)) :
    midpoint ν r θ = ↑(normalized x r θ) := by
  have _ := ht.finite
  rw [angle_identity (F := Quench.Thermal.midpoint ν r) (fun _ => ht.analytic r)
    (fun _ => base_analytic r x) (show (θ:ℂ).re ∈ Ioo 0 (2*π) from hθ)]
  · rw [base_real,normalized,cylinder,ofReal_div,ofReal_cpow (mul_nonneg zero_le_two
      (sub_nonneg.mpr ((Real.cos_le_one _).trans (Real.one_le_cosh _))))]
  refine Eventually.of_forall fun t => ?_
  have hp := mul_pos zero_lt_two (add_pos (Real.cosh_pos r) (Real.cosh_pos (-t)))
  rw [show (π:ℂ)+t*I = π- ↑(-t)*I by push_cast;ring,midpoint_frequency,
    (nullProduct_joint hx hx').mp h,ofReal_div,ofReal_cpow hp.le,
    base,cos_pi_sub,cos_mul_I,sub_neg_eq_add]
  push_cast
  rfl

theorem MidpointPair.product_iff {C : ℝ → ℝ → ℝ} (h : MidpointPair ν C)
    (ht : ExponentialMoments ν Prod.snd) (hc : RegularCylinder C) (hx : 0 < x) (hx' : x < 1) :
    Agree C (normalized x) ↔ NullProduct ν x := by
  have _ := ht.finite
  refine ⟨fun he => (nullProduct_joint hx hx').mpr (h.jointFourier
    ⟨h.momentum hx ht he,ht⟩ he),fun hp r hr => ?_⟩
  have he : EqOn (C r) (normalized x r) (Ioo 0 (2*π)) := by
    intro θ hθ
    exact ofReal_injective ((h r hr θ hθ).symm.trans (hp.midpoint ht hx hx' r hθ))
  have hh := he.closure (hc.section_continuous hr)
    ((normalized_regular hx hx').section_continuous hr)
  rw [closure_Ioo (by positivity : 0 < 2*π).ne] at hh
  exact hh.mono Ioc_subset_Icc_self

theorem CylinderLimit.product_iff {C : ℝ → ℝ → ℝ} {σ : ℕ → ℝ → FiniteMeasure ℝ}
    (hl : CylinderLimit σ C) (h : MidpointPair ν C) (ht : ExponentialMoments ν Prod.snd)
    (hc : RegularCylinder C) (hx : 0 < x) (hx' : x < 1) :
    ThermalLimit σ (profile x) ↔ NullProduct ν x :=
  (hl.thermal_iff hc hx hx').trans (h.product_iff ht hc hx hx')

end Quench.Thermal
end
