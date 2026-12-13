module

public import Squeezing.GraphEnergyRadialJoint
public import Squeezing.DiffuseTransition

@[expose] public section

/-!
# Critical variance from the ordered side
-/

noncomputable section
namespace Squeezing.GraphEnergy.Radial
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert
open Conjecture Exchange CollectiveTraces QuarticThermal QuarticThermal.Distance
open scoped InnerProductSpace

variable {N : ℕ} {ι : Type} [Fintype ι]

open Gaussian (step step_pos step_normal step_le system charge)
open MeanField Sharp
open Layer.Thermal (Ordered)
open RotationSpectrum (Magnet Wave empirical empirical_integral normal normal_char)
open MeasureTheory ProbabilityTheory
variable {P : Mat N} {u v c m L J Jz β : ℝ} {w : Magnet N} {α : ℝ → ℝ}

open Filter
open scoped Topology
variable {n : ℕ → ℕ} {T : ∀ k, Mat (n k)} {r U W M E : ℕ → ℝ}

def reducedSlope (u m : ℝ) := 1 - u*(1-4*m^2)/2

theorem reduced_pos (hm : Ordered u m) : 0 < reducedSlope u m :=
  pos_of_mul_pos_right (slope_pos hm) (half_pos hm.positive).le

theorem supercritical (hm : Ordered u m) : 2 < u :=
  (Phase.ordered_iff (Or.inl hm)).mp hm.radius

theorem radius_ratio (hm : Ordered u m) :
    |m^2/(u-2)-3/8| ≤ DiffuseSpin.transitionCost u * (u-2) / 4 := by
  have hp := sub_pos.mpr (supercritical hm)
  have h := DiffuseSpin.phase_tangent (Or.inl hm : Phase u m)
  rw [max_eq_right hp.le,abs_le] at h
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hp]
    linarith only [h.1]
  rw [sub_le_iff_le_add,div_le_iff₀ hp]
  linarith only [h.2]

theorem critical_ratio (hu : Tendsto U atTop (𝓝 2)) (hm : ∀ᶠ k in atTop, Ordered (U k) (M k)) :
    Tendsto (fun k => M k ^ 2 / (U k - 2)) atTop (𝓝 (3/8)) := by
  have hh := (((DiffuseSpin.transition_continuous.tendsto _).comp hu).mul (hu.sub_const 2)).div_const 4
  rw [sub_self,mul_zero,zero_div] at hh
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hh
  filter_upwards [hm] with k hk
  rw [Real.dist_eq]
  exact radius_ratio hk

theorem critical_reduced (hu : Tendsto U atTop (𝓝 2)) (hm : ∀ᶠ k in atTop, Ordered (U k) (M k)) :
    Tendsto (fun k => reducedSlope (U k) (M k)/(U k - 2)) atTop (𝓝 1) := by
  have hh := ((hu.mul (critical_ratio hu hm)).const_mul 2).sub_const (1/2)
  norm_num at hh
  refine hh.congr' ?_
  filter_upwards [hm] with k hk
  have hp := sub_pos.mpr (supercritical hk)
  unfold reducedSlope
  field_simp
  ring

theorem critical_slope (hu : Tendsto U atTop (𝓝 2)) (hm : ∀ᶠ k in atTop, Ordered (U k) (M k)) :
    Tendsto (fun k => gapSlope (U k) (M k)/(U k-2)) atTop (𝓝 1) := by
  have hh := (hu.div_const 2).mul (critical_reduced hu hm)
  norm_num at hh
  refine hh.congr fun k => ?_
  rw [gapSlope,reducedSlope]
  ring

theorem critical_variance (hu : Tendsto U atTop (𝓝 2)) (hm : ∀ᶠ k in atTop, Ordered (U k) (M k)) :
    Tendsto (fun k => lengthVariance (U k) (M k)) atTop (𝓝 (3/8)) := by
  have h₁ := critical_ratio hu hm
  have h₂ := critical_reduced hu hm
  have h₃ : Tendsto (fun k => M k ^ 2) atTop (𝓝 0) := by
    have hh := h₁.mul (hu.sub_const 2)
    rw [sub_self,mul_zero] at hh
    refine hh.congr' ?_
    filter_upwards [hm] with k hk
    exact div_mul_cancel₀ _ (sub_pos.mpr (supercritical hk)).ne'
  have hh := (h₁.mul ((h₃.const_mul 4).const_sub 1)).div h₂ one_ne_zero
  norm_num at hh
  refine hh.congr' ?_
  filter_upwards [hm] with k hk
  have hp := (sub_pos.mpr (supercritical hk)).ne'
  rw [lengthVariance,←div_mul_eq_mul_div]
  change M k ^ 2 / (U k-2) * (1-4*M k^2) / (reducedSlope (U k) (M k)/(U k-2)) =
    M k ^ 2 / reducedSlope (U k) (M k) * (1-4*M k^2)
  rw [div_mul_eq_mul_div,div_div_div_cancel_right₀ hp,div_mul_eq_mul_div]


end Squeezing.GraphEnergy.Radial
