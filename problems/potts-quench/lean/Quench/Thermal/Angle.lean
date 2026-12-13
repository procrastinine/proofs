module

public import Quench.Thermal.Loop

/-!
# The remaining angular amplitude

At unit spatial separation, a midpoint measurement gives analyticity
throughout the open angular strip and boundedness on its central half.
After dividing by the reference cylinder and rescaling the period,
the resulting growth rate is x/2, below the first Fourier frequency.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Complex
open scoped Real

namespace Quench.Thermal

def AngularStrip (f : ℝ → ℝ) : Prop :=
  ∃ A : ℂ → ℂ, (∀ z, z.re ∈ Ioo 0 (2*π) → AnalyticAt ℂ A z) ∧
    (∀ t ∈ Ioo 0 (2*π), A t = ↑(f t)) ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z, z.re ∈ Icc (π/2) (3*π/2) → ‖A z‖ ≤ M

def angular (x : ℝ) (f : ℝ → ℝ) (θ : ℝ) :=
  f θ * (2*(Real.cosh 1-Real.cos θ))^x

def angularBranch (x : ℝ) (A : ℂ → ℂ) (z : ℂ) := A z * base 1 z ^ (x:ℂ)

def halfAngle (z : ℂ) := (π+z)/2

variable {A : ℂ → ℂ} {f : ℝ → ℝ} {x : ℝ}

theorem base_bound (z : ℂ) :
    ‖base 1 z‖ ≤ (2*Real.cosh 1 + 2) * Real.exp |z.im| := by
  have he := Real.one_le_exp_iff.mpr (abs_nonneg z.im)
  have hc : ‖2 * cos z‖ ≤ 2 * Real.exp |z.im| := by
    rw [two_cos,two_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_exp,Real.exp_le_exp]
      simpa using neg_le_abs z.im
    · rw [norm_exp,Real.exp_le_exp]
      simpa using le_abs_self z.im
  rw [base,mul_sub,add_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ hc)
  rw [← ofReal_ofNat,← ofReal_mul,norm_real,Real.norm_eq_abs,
    abs_of_pos (mul_pos zero_lt_two (Real.cosh_pos 1))]
  exact le_mul_of_one_le_right (mul_pos zero_lt_two (Real.cosh_pos _)).le he

theorem angular_analytic (x : ℝ) (ha : ∀ z, z.re ∈ Ioo 0 (2*π) → AnalyticAt ℂ A z)
    (z : ℂ) (hz : z.re ∈ Ioo 0 (2*π)) : AnalyticAt ℂ (angularBranch x A) z := by
  have hd : DifferentiableOn ℂ (angularBranch x A) {w | w.re ∈ Ioo 0 (2*π)} := by
    intro w hw
    have hb : DifferentiableAt ℂ (base 1) w := by unfold base;fun_prop
    exact ((ha w hw).differentiableAt.mul
      (hb.cpow_const (c := (x:ℂ)) (base_slit one_pos hw))).differentiableWithinAt
  exact hd.analyticAt ((continuous_re.tendsto z).eventually (isOpen_Ioo.mem_nhds hz))

theorem angular_real (x : ℝ) (he : ∀ t ∈ Ioo 0 (2*π), A t = ↑(f t))
    (t) (ht : t ∈ Ioo 0 (2*π)) : angularBranch x A t = ↑(angular x f t) := by
  rw [angularBranch,he t ht,base_real,angular,ofReal_mul (f t),ofReal_cpow (cylinder_gap one_pos _).le]

theorem angular_period (x : ℝ) (ha : ∀ z, z.re ∈ Ioo 0 (2*π) → AnalyticAt ℂ A z)
    (he : ∀ t ∈ Ioo 0 (2*π), A t = ↑(f t))
    (hp : ∀ t ∈ Ioo 0 π, angular x f (t+π) = angular x f t)
    (z : ℂ) (hz : z.re ∈ Ioo 0 π) : angularBranch x A (z+π) = angularBranch x A z := by
  let S := {w : ℂ | 0 < w.re} ∩ {w : ℂ | w.re < π}
  have hc : Convex ℝ S := (convex_halfSpace_gt reLm.isLinear 0).inter (convex_halfSpace_lt reLm.isLinear π)
  have h₁ : AnalyticOnNhd ℂ (fun z => angularBranch x A (z+π)) S := by
    intro w hw
    have ht : (w + (π:ℂ)).re ∈ Ioo 0 (2*π) := by
      rw [add_re,ofReal_re]
      have hh : 0 < w.re ∧ w.re < π := hw
      constructor <;> linarith [hh.1,hh.2,Real.pi_pos]
    exact (angular_analytic x ha _ ht).comp (f := fun z : ℂ => z+π) (by fun_prop)
  have h₂ : AnalyticOnNhd ℂ (angularBranch x A) S := fun w hw =>
    angular_analytic x ha _ ⟨hw.1,hw.2.trans (by linarith [Real.pi_pos])⟩
  have hm : 0 < π/2 := half_pos Real.pi_pos
  have hn := half_lt_self Real.pi_pos
  have ht : Tendsto ofReal (𝓝[≠] (π/2)) (𝓝[≠] (↑(π/2):ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨(continuous_ofReal.tendsto _).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact fun h => ht (ofReal_injective h)
  refine h₁.eqOn_of_preconnected_of_frequently_eq h₂ hc.isPreconnected
    (show (↑(π/2):ℂ) ∈ S from ⟨hm,hn⟩) ?_ hz
  apply ht.frequently
  have hu : ∀ᶠ t in 𝓝 (π/2), t ∈ Ioo 0 π := Ioo_mem_nhds hm hn
  refine (hu.filter_mono nhdsWithin_le_nhds).frequently.mono ?_
  intro t ht
  rw [← ofReal_add,angular_real x he _ ⟨by linarith [ht.1,Real.pi_pos],by linarith [ht.2]⟩,
    angular_real x he _ ⟨ht.1,by linarith [ht.2,Real.pi_pos]⟩,hp t ht]

theorem halfAngle_re (z : ℂ) : (halfAngle z).re = (π+z.re)/2 := by
  simp only [halfAngle,div_ofNat_re,add_re,ofReal_re]

theorem halfAngle_im (z : ℂ) : (halfAngle z).im = z.im/2 := by
  simp only [halfAngle,div_ofNat_im,add_im,ofReal_im,zero_add]

theorem halfAngle_real (t : ℝ) : halfAngle t = ↑((π+t)/2) := by
  simp only [halfAngle,ofReal_div,ofReal_add,ofReal_ofNat]

theorem halfAngle_range {z : ℂ} (hz : z.re ∈ Icc 0 (2*π)) :
    (halfAngle z).re ∈ Icc (π/2) (3*π/2) := by
  rw [halfAngle_re]
  constructor <;> linarith [hz.1,hz.2]

theorem angular_loop (hx : 0 < x) (hx' : x < 1)
    (ha : ∀ z, z.re ∈ Ioo 0 (2*π) → AnalyticAt ℂ A z)
    (he : ∀ t ∈ Ioo 0 (2*π), A t = ↑(f t))
    (hb : ∃ M : ℝ, 0 ≤ M ∧ ∀ z, z.re ∈ Icc (π/2) (3*π/2) → ‖A z‖ ≤ M)
    (hp : ∀ t ∈ Ioo 0 π, angular x f (t+π) = angular x f t) :
    PeriodStrip (angularBranch x A ∘ halfAngle) := by
  obtain ⟨M,hM,hb⟩ := hb
  have hc := Real.cosh_pos 1
  refine ⟨fun z hz => ?_,fun y => ?_,x/2,M*(2*Real.cosh 1 + 2)^x,by linarith,
    by positivity,fun z hz hi => ?_⟩
  · have ht := halfAngle_range hz
    exact (angular_analytic x ha _ ⟨by linarith [ht.1,Real.pi_pos],
      by linarith [ht.2,Real.pi_pos]⟩).comp (f := halfAngle) (by unfold halfAngle;fun_prop)
  · have ht : (halfAngle (y*I)).re ∈ Ioo 0 π := by
      simp only [halfAngle_re,mul_re,ofReal_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_zero,
        add_zero]
      exact ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩
    simp only [Function.comp_apply]
    rw [show halfAngle (↑(2*π) + y*I) = halfAngle (y*I) + π by unfold halfAngle;push_cast;ring]
    exact angular_period x ha he hp _ ht
  · rw [Function.comp_apply,angularBranch,norm_mul,norm_cpow_real]
    refine (mul_le_mul (hb _ (halfAngle_range hz))
      (Real.rpow_le_rpow (norm_nonneg _) (base_bound _) hx.le) (by positivity) hM).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le,← Real.exp_mul,halfAngle_im,
      abs_of_nonneg (by positivity),show z.im/2*x = x/2*z.im by ring,mul_assoc]

end Quench.Thermal
end
