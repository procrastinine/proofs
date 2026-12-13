module

public import Squeezing.GraphEnergyRadialCritical

@[expose] public section

/-!
# Control of the radial error constants as temperature varies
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

theorem allowance_tendsto (hu : 0 < u) (hj : v < u) (hc : 0 < c)
    (hU : Tendsto U atTop (𝓝 u)) (hW : Tendsto W atTop (𝓝 v)) :
    Tendsto (fun k => allowance (U k) (W k) c) atTop (𝓝 (allowance u v c)) := by
  have hp := multiplier_tendsto hu hc hU
  have hw := width_tendsto c hU
  have hw' := (width_pos hu hc).ne'
  exact ((hp.div hw hw').add (hp.div (hU.sub hW) (sub_pos.mpr hj).ne')).add
    (((hp.add_const (Real.log 2)).div hw hw').const_mul 2)

def numerator (u v c : ℝ) := steinCost u v c + expansionCost u * (1 + varianceCost u v c)

theorem numerator_tendsto (hu : 0 < u) (hj : v < u) (hc : 0 < c)
    (hU : Tendsto U atTop (𝓝 u)) (hW : Tendsto W atTop (𝓝 v)) :
    Tendsto (fun k => numerator (U k) (W k) c) atTop (𝓝 (numerator u v c)) := by
  have ha := allowance_tendsto hu hj hc hU hW
  have hf := ((hU.pow 4).const_mul 2304).mul ((ha.const_mul 9).add_const 1)
  have hk := hf.add ((hU.pow 2).mul (ha.add_const (1/2)))
  have ht : Tendsto (fun k => thirdCost (U k)) atTop (𝓝 (thirdCost u)) :=
    (((hU.pow 2).const_mul 16).pow 2).const_add (1/4)
  have hs : Tendsto (fun k => steinCost (U k) (W k) c) atTop (𝓝 (steinCost u v c)) :=
    ((((hW.mul ha).add (hk.const_mul 2)).add ((hk.const_mul 2).div hU hu.ne')).add
      ((ht.const_mul 3).div ((hU.pow 2).const_mul 2) (by positivity)))
  have he : Continuous expansionCost := by unfold expansionCost; fun_prop
  have hv := (Gaussian.radialCost_tendsto hu hc hU hW).add (ha.const_mul 2)
  exact hs.add (((he.tendsto u).comp hU).mul (hv.const_add 1))

theorem slope_tendsto (hU : Tendsto U atTop (𝓝 u)) (hM : Tendsto M atTop (𝓝 m)) :
    Tendsto (fun k => gapSlope (U k) (M k)) atTop (𝓝 (gapSlope u m)) :=
  (hU.div_const 2).mul (((hU.mul (((hM.pow 2).const_mul 4).const_sub 1)).div_const 2).const_sub 1)

theorem ordered_variance (hm : Ordered u m)
    (hU : Tendsto U atTop (𝓝 u)) (hM : Tendsto M atTop (𝓝 m)) :
    Tendsto (fun k => lengthVariance (U k) (M k)) atTop (𝓝 (lengthVariance u m)) := by
  have hx := ((hM.pow 2).const_mul 4).const_sub 1
  exact ((hM.pow 2).mul hx).div (((hU.mul hx).div_const 2).const_sub 1) (reduced_pos hm).ne'

theorem scaled_fourier_cost (hu : 0 < u) (hj : v < u) (hc : 0 < c)
    (hU : Tendsto U atTop (𝓝 u)) (hW : Tendsto W atTop (𝓝 v))
    (hr : Tendsto (fun k => E k / gapSlope (U k) (M k)) atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun k => fourierCost (U k) (W k) (M k) c t * E k) atTop (𝓝 0) := by
  have hh := ((((numerator_tendsto hu hj hc hU hW).mul hr).const_mul (2 * |t|)).mul_const
    (testCost t))
  rw [mul_zero,mul_zero,zero_mul] at hh
  refine hh.congr fun k => ?_
  rw [fourierCost,linearCost,numerator]
  ring

theorem critical_precision (hu : Tendsto U atTop (𝓝 2))
    (hm : ∀ᶠ k in atTop, Ordered (U k) (M k))
    (hr : Tendsto (fun k => E k / (U k - 2)) atTop (𝓝 0)) :
    Tendsto (fun k => E k / gapSlope (U k) (M k)) atTop (𝓝 0) := by
  have hh := hr.div (critical_slope hu hm) one_ne_zero
  rw [zero_div] at hh
  refine hh.congr' ?_
  filter_upwards [hm] with k hk
  exact div_div_div_cancel_right₀ (sub_pos.mpr (supercritical hk)).ne' _ _


end Squeezing.GraphEnergy.Radial
