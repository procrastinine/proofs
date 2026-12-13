module

public import Squeezing.PairFrequencyGrid
public import Squeezing.PairFrequencyIntegral

@[expose] public section

/-!
# Half-line integrals for a power-law frequency distribution

After rescaling the cumulative frequency coordinate, the variance
kernel is continuous and dominated by twice the squared duration
kernel. This gives both an explicit duration integral and a strictly
positive variance integral for every exponent between zero and two.
-/

noncomputable section
namespace Squeezing.PairNoise.Frequency

open Filter MeasureTheory Set
open scoped Topology

variable {γ x y : ℝ}

def shape (γ x : ℝ) := kernel (x^(1/γ:ℝ))

def cap (γ x : ℝ) := 1 / (max 1 (x^(1/γ:ℝ)))^2

def area (γ : ℝ) := ∫ x in Ioi (0:ℝ), shape γ x

theorem cap_nonneg (γ x : ℝ) : 0 ≤ cap γ x := by unfold cap; positivity

theorem cap_small (hγ : 0 < γ) (hx : 0 < x) (hx' : x ≤ 1) : cap γ x = 1 := by
  rw [cap,max_eq_left (Real.rpow_le_one hx.le hx' (by positivity : 0 ≤ 1/γ)),one_pow,div_one]

theorem cap_large (hγ : 0 < γ) (hx : 1 ≤ x) : cap γ x = x^(-2/γ:ℝ) := by
  have hx' := zero_le_one.trans hx
  rw [cap,max_eq_right (Real.one_le_rpow hx (by positivity : 0 ≤ 1/γ)),one_div,
    show -2/γ = -(1/γ*(2:ℕ)) by norm_num; ring,Real.rpow_neg hx',Real.rpow_mul hx',
    Real.rpow_natCast]

theorem exponent (hγ : 0 < γ) (hu : γ < 2) : -2/γ < -1 := by
  rw [div_lt_iff₀ hγ]
  linarith

theorem cap_integrable (hγ : 0 < γ) (hu : γ < 2) : IntegrableOn (cap γ) (Ioi 0) := by
  rw [←Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1)]
  apply IntegrableOn.union
  · apply (integrableOn_const (C:=(1:ℝ)) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).congr_fun
    · exact fun _ hx => (cap_small hγ hx.1 hx.2).symm
    exact measurableSet_Ioc
  exact (integrableOn_Ioi_rpow_of_lt (exponent hγ hu) zero_lt_one).congr_fun
    (fun _ hx => (cap_large hγ hx.le).symm) measurableSet_Ioi

theorem cap_integral (hγ : 0 < γ) (hu : γ < 2) :
    (∫ x in Ioi (0:ℝ), cap γ x) = 2/(2-γ) := by
  have hi := cap_integrable hγ hu
  have he : (∫ x in Ioc (0:ℝ) 1, cap γ x) = ∫ _x in Ioc (0:ℝ) 1, (1:ℝ) :=
    setIntegral_congr_fun measurableSet_Ioc (fun _ hx => cap_small hγ hx.1 hx.2)
  have ht : (∫ x in Ioi (1:ℝ), cap γ x) = ∫ x in Ioi (1:ℝ), x^(-2/γ:ℝ) :=
    setIntegral_congr_fun measurableSet_Ioi (fun _ hx => cap_large hγ hx.le)
  rw [←Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1),
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi zero_le_one)),
    he,ht,setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left zero_le_one,smul_eq_mul,
    integral_Ioi_rpow_of_lt (exponent hγ hu) zero_lt_one,Real.one_rpow]
  have hp : -2+γ ≠ 0 := by linarith
  have := sub_pos.mpr hu
  field_simp
  ring

theorem cap_envelope (hγ : 0 < γ) (hu : γ < 2) : Envelope (cap γ) (cap γ) := by
  refine ⟨?_,?_,cap_integrable hγ hu⟩
  · intro x hx
    unfold cap
    exact continuousAt_const.div
      ((continuousAt_const.max (Real.continuous_rpow_const
        (by positivity : 0 ≤ 1/γ)).continuousAt).pow 2) (by positivity)
  intro x y hx hy
  rw [Real.norm_eq_abs,abs_of_nonneg (cap_nonneg _ _)]
  unfold cap
  apply one_div_le_one_div_of_le (by positivity)
  exact pow_le_pow_left₀ (by positivity)
    (max_le_max le_rfl (Real.rpow_le_rpow hx.le hy (by positivity : 0 ≤ 1/γ))) 2

theorem shape_envelope (hγ : 0 < γ) (hu : γ < 2) :
    Envelope (shape γ) (fun x => 2*cap γ x) := by
  refine ⟨?_,?_,(cap_integrable hγ hu).const_mul 2⟩
  · exact fun _ _ => (kernel_continuous.comp
      (Real.continuous_rpow_const (by positivity : 0 ≤ 1/γ))).continuousAt
  intro x y hx hy
  have ht := (cap_envelope hγ hu).bounded x y hx hy
  rw [Real.norm_eq_abs,abs_of_nonneg (cap_nonneg _ _)] at ht
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ)≤2))
  rw [shape,Real.norm_eq_abs,abs_of_nonneg (kernel_nonneg _),cap]
  have hp := Real.rpow_pos_of_pos (hx.trans_le hy) (1/γ)
  rcases le_total (y^(1/γ:ℝ)) 1 with h|h
  · rw [max_eq_left h,one_pow,div_one]
    linarith only [kernel_le (y^(1/γ:ℝ))]
  rw [max_eq_right h,←mul_div_assoc,mul_one]
  exact kernel_tail hp

theorem shape_integrable (hγ : 0 < γ) (hu : γ < 2) : IntegrableOn (shape γ) (Ioi 0) := by
  have he := shape_envelope hγ hu
  apply Integrable.mono' he.integrable
    (kernel_continuous.comp
      (Real.continuous_rpow_const (by positivity : 0 ≤ 1/γ))).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact he.bounded x x hx le_rfl

theorem shape_lower (hγ : 0 < γ) (x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) : 1/8 ≤ shape γ x := by
  let t := x^(1/γ:ℝ)/2
  have ht : 0 < t := half_pos (Real.rpow_pos_of_pos hx.1 _)
  have ht' : t ≤ 1/2 :=
    div_le_div_of_nonneg_right (Real.rpow_le_one hx.1.le hx.2 (by positivity)) (by norm_num)
  have hc := Real.cos_le_sinc (show |t| < Real.pi/2 by rw [abs_of_pos ht]; linarith [Real.two_le_pi])
  have hs : 1/2 ≤ Real.sinc t := by nlinarith [Real.one_sub_sq_div_two_le_cos (x:=t)]
  change 1/8 ≤ Real.sinc t^2/2
  nlinarith


theorem area_pos (hγ : 0 < γ) (hu : γ < 2) : 0 < area γ := by
  have hi := shape_integrable hγ hu
  have hl : Ioc (0:ℝ) 1 ⊆ Ioi 0 := Ioc_subset_Ioi_self
  have h := shape_lower hγ
  have hh := setIntegral_mono_on
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    (hi.mono_set hl) measurableSet_Ioc h
  rw [setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left zero_le_one,smul_eq_mul] at hh
  exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 1*(1/8)) (hh.trans
    (setIntegral_mono_set hi (Eventually.of_forall fun _ => kernel_nonneg _)
      (Eventually.of_forall fun _ hx => hl hx)))

theorem area_formula (hγ : 0 < γ) :
    area γ = γ * ∫ u in Ioi (0:ℝ), (1-Real.cos u)*u^(γ-3) := by
  rw [area,←integral_comp_rpow_Ioi_of_pos hγ,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  dsimp only
  rw [smul_eq_mul,shape,←Real.rpow_mul hu.le,mul_one_div_cancel hγ.ne',Real.rpow_one,
    kernel_eq hu.ne',show γ-3=γ-1-2 by ring,Real.rpow_sub hu (γ-1) 2,Real.rpow_two]
  ring

theorem area_one : area 1 = Real.pi/2 := by
  simpa only [area,shape,div_one,Real.rpow_one] using! kernel_integral

end Squeezing.PairNoise.Frequency
