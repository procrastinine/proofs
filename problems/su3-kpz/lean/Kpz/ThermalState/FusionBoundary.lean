import Kpz.ThermalState.FusionTest

/-!
# The point mass at the boundary radius
-/

noncomputable section

open Real Filter MeasureTheory Kpz.Profile Kpz.Profile.Cut Kpz.Profile.Scatter.Cell
open scoped Topology BigOperators

namespace Kpz.ThermalState.Fusion

variable {d n : ℕ}


open Jet.Cauchy
open scoped BoundedContinuousFunction

variable {y : ℝ} {k : ℤ} (φ : ℝ →ᵇ ℂ)

lemma test_edge (hl : 0 ≤ (k:ℝ)-2*y) (hr : 0 ≤ (k:ℝ)+2*y) :
    (fun u => φ u * edgePair k y u) =
      fun u => ((2*π:ℝ):ℂ)*(φ u*(law (k+2*y) u:ℂ) + φ u*(law (k-2*y) u:ℂ)) := by
  funext u
  rw [edge_pair u hl hr]
  ring

lemma edge_integrable (hk : 1 ≤ k) (hy : 0 ≤ y) (hy' : y ≤ 1/2) :
    Integrable (fun u => φ u * edgePair k y u) := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hl : 0 ≤ (k:ℝ)-2*y := by linarith
  have hr : 0 ≤ (k:ℝ)+2*y := by linarith
  rw [test_edge φ hl hr]
  exact ((law_integrable φ _ hr).add (law_integrable φ _ hl)).const_mul _

def edgeValueTest (φ : ℝ →ᵇ ℂ) (k : ℤ) (y : ℝ) :=
  ((2*π:ℝ):ℂ) * (dilute φ ((k:ℝ)+2*y) + dilute φ ((k:ℝ)-2*y))

lemma edge_inside (hk : 1 ≤ k) (hy : 0 ≤ y) (hy' : y < 1/2) :
    (∫ u, φ u * edgePair k y u) = edgeValueTest φ k y := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hl : 0 < (k:ℝ)-2*y := by linarith
  have hr : 0 < (k:ℝ)+2*y := by linarith
  rw [test_edge φ hl.le hr.le,integral_const_mul,
    integral_add (law_integrable φ _ hr.le) (law_integrable φ _ hl.le),
    dilute_scale φ hr,dilute_scale φ hl,edgeValueTest]

lemma edge_boundary (hk : 1 ≤ k) :
    edgeValueTest φ k (1/2) = (∫ u, φ u * edgePair k (1/2) u) +
      if k = 1 then ((2*π:ℝ):ℂ)*φ 0 else 0 := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hl : 0 ≤ (k:ℝ)-2*(1/2) := by linarith
  have hr : 0 < (k:ℝ)+2*(1/2) := by linarith
  rw [test_edge φ hl hr.le,integral_const_mul,
    integral_add (law_integrable φ _ hr.le) (law_integrable φ _ hl),
    dilute_scale φ hr,edgeValueTest]
  split
  · subst k
    norm_num [dilute_zero,law]
    ring
  · rename_i he
    have hp : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    rw [add_zero,dilute_scale φ (by linarith : 0 < (k:ℝ)-2*(1/2))]

lemma edge_limit (hk : 1 ≤ k) :
    Tendsto (fun y => ∫ u, φ u * edgePair k y u) (𝓝[<] (1/2:ℝ))
      (𝓝 ((∫ u, φ u * edgePair k (1/2) u) + if k = 1 then ((2*π:ℝ):ℂ)*φ 0 else 0)) := by
  have hc : Continuous (edgeValueTest φ k) :=
    continuous_const.mul (((dilute_continuous φ).comp
      (continuous_const.add (continuous_const.mul continuous_id'))).add
      ((dilute_continuous φ).comp (continuous_const.sub (continuous_const.mul continuous_id'))))
  rw [←edge_boundary φ hk]
  refine (hc.continuousWithinAt (s := Set.Iio (1/2:ℝ)) (x := 1/2)).tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with y hy hy'
  exact (edge_inside φ hk (le_of_lt hy') hy).symm

end Kpz.ThermalState.Fusion
