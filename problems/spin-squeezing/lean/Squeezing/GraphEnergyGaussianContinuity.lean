module

public import Squeezing.WeightedGraph

@[expose] public section

/-!
# Uniformity of the torque estimate in temperature

Both the inverse temperature and the free-energy comparison cost can
vary with the volume. The finite constants remain bounded whenever
these parameters converge in the interior of the easy-plane region.
-/

noncomputable section
namespace Squeezing
open Filter GraphEnergy
open scoped Topology

variable {α : Type*} {l : Filter α} {J Jz c β m u : ℝ} {b M : α → ℝ}

namespace GraphEnergy.Sharp

theorem width_tendsto (c : ℝ) (hb : Tendsto b l (𝓝 u)) :
    Tendsto (fun i => width (b i) c) l (𝓝 (width u c)) :=
  tendsto_const_nhds.min ((hb.mul_const _).div_const _)

theorem multiplier_tendsto (hu : 0 < u) (hc : 0 < c) (hb : Tendsto b l (𝓝 u)) :
    Tendsto (fun i => multiplier (b i) (width (b i) c)) l (𝓝 (multiplier u (width u c))) := by
  have hh : ContinuousAt (fun p : ℝ × ℝ => multiplier p.1 p.2) (u,width u c) := by
    have hx : (u,width u c).2 ≠ 0 := (width_pos hu hc).ne'
    unfold multiplier modeCost sizeFactor rowBound
    fun_prop (disch := exact hx)
  exact hh.tendsto.comp (hb.prodMk_nhds (width_tendsto c hb))

theorem limit_tendsto (Jz : ℝ) (hu : 0 < β*J/2) (hc : 0 < c) (hb : Tendsto b l (𝓝 β)) :
    Tendsto (fun i => limit J Jz (b i) c) l (𝓝 (limit J Jz β c)) :=
  (multiplier_tendsto hu hc ((hb.mul_const J).div_const 2)).const_add 1

theorem strength_tendsto (J Jz c : ℝ) (hb : Tendsto b l (𝓝 β)) :
    Tendsto (fun i => strength J Jz (b i) c) l (𝓝 (strength J Jz β c)) :=
  (width_tendsto c ((hb.mul_const J).div_const 2)).div_const _

end GraphEnergy.Sharp

namespace WeightedTorque

theorem prefactor_tendsto (hJ : Jz < J) (hu : 0 < β*J/2) (hc : 0 < c)
    (hb : Tendsto b l (𝓝 β)) (hm : Tendsto M l (𝓝 m)) :
    Tendsto (fun i => prefactor J Jz (b i) c (M i)) l (𝓝 (prefactor J Jz β c m)) := by
  have hz := Sharp.strength_pos hJ hu hc
  have hs := Sharp.strength_tendsto J Jz c hb
  have hq := Sharp.limit_tendsto Jz hu hc hb
  have hk : Tendsto (fun i => constant J Jz (b i)) l (𝓝 (constant J Jz β)) := by
    have ht : Continuous (fun t => constant J Jz t) := by
      unfold constant curvature
      fun_prop
    exact (ht.tendsto _).comp hb
  have hx : ContinuousAt (fun p : ℝ × ℝ => multiplier p.1 p.2)
      (constant J Jz β,Sharp.strength J Jz β c) := by
    have hh : (constant J Jz β,Sharp.strength J Jz β c).2 ≠ 0 := hz.ne'
    unfold multiplier baseline
    fun_prop (disch := exact hh)
  have hy := (hm.const_add 1).add hq
  exact (hx.tendsto.comp (hk.prodMk_nhds hs)).mul (hy.add (hy.div hs hz.ne'))

end WeightedTorque

end Squeezing
