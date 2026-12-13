module

public import Squeezing.GraphEnergyGaussianFinite
public import Squeezing.GraphEnergyGaussianContinuity

@[expose] public section

/-!
# Temperature dependence of finite error bounds

The scale in the Ward estimate stays finite at the ordering transition
provided that the axial coupling is strictly smaller than the transverse
coupling. The ordered length enters only through the small parameter.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace

open GraphDynamics DiffuseSpin Filter
open scoped Topology
variable {α : Type*} {l : Filter α} {J Jz c β u v K a : ℝ} {b U V L A : α → ℝ}

theorem sensitivity_tendsto (c : ℝ) (hU : Tendsto U l (𝓝 u)) :
    Tendsto (fun i => sensitivity (U i) c) l (𝓝 (sensitivity u c)) := by
  have hh : ContinuousAt (fun x => 1/(8*tiltCost x)) u := by
    have ht : 8*tiltCost u ≠ 0 := (mul_pos (by norm_num) (tiltCost_pos u)).ne'
    unfold tiltCost at ht ⊢
    fun_prop (disch := exact ht)
  exact ((width_tendsto c hU).div_const 4).min (hh.tendsto.comp hU)

theorem radialCost_tendsto (hu : 0 < u) (hc : 0 < c)
    (hU : Tendsto U l (𝓝 u)) (hV : Tendsto V l (𝓝 v)) :
    Tendsto (fun i => radialCost (U i) (V i) c) l (𝓝 (radialCost u v c)) := by
  have hs := sensitivity_tendsto c hU
  have hx := sensitivity_pos hu hc
  have hp : Tendsto (fun i => price (sensitivity (U i) c)) l (𝓝 (price (sensitivity u c))) :=
    tendsto_const_nhds.sub (((hs.div_const 2).log (half_pos hx).ne').div_const 2)
  have hk : Tendsto (fun i => localNorm (U i) (V i)) l (𝓝 (localNorm u v)) :=
    ((hU.abs.div_const 4).add (hU.abs.div_const 4)).add (hV.abs.div_const 4)
  exact ((((multiplier_tendsto hu hc hU).add hp.abs).add_const 1).add
    (hk.const_mul 640)).div hs hx.ne'

theorem scaleCost_tendsto (hj : Jz < J) (hβ : 0 < β) (hu : 0 < β*J/2) (hc : 0 < c)
    (hb : Tendsto b l (𝓝 β)) :
    Tendsto (fun i => scaleCost J Jz (b i) c) l (𝓝 (scaleCost J Jz β c)) := by
  have ha := mul_pos hβ (sub_pos.mpr hj)
  have hU := (hb.mul_const J).div_const 2
  have ht : Tendsto (fun i => tailCost J Jz (b i) c) l (𝓝 (tailCost J Jz β c)) :=
    ((multiplier_tendsto hu hc hU).abs.add_const 1).div
      ((hb.mul_const (J-Jz)).div_const 2) (half_pos ha).ne'
  have hs : Tendsto (fun i => torqueCost J Jz (b i) c) l (𝓝 (torqueCost J Jz β c)) :=
    WeightedTorque.prefactor_tendsto hj hu hc hb (limit_tendsto Jz hu hc hb)
  have hr := radialCost_tendsto hu hc hU ((hb.mul_const Jz).div_const 2)
  have hm := (((ht.const_add 1).mul ((hr.abs.add (ht.const_mul 4)).const_mul 3)).add ht)
  have hg := (((hb.mul hs).pow 2).const_mul 16).add ((hb.mul_const (J-Jz)).pow 2)
  exact ((((hb.mul_const (J-Jz)).abs.const_add 1).add
    (((ht.pow 2).const_mul 2).add ht).abs).add hm.abs).add hg.abs

theorem price_tendsto (T : ℝ) (hL : Tendsto L l (𝓝 K)) :
    Tendsto (fun i => Criteria.price (L i) T) l (𝓝 (Criteria.price K T)) := by
  have ht : Continuous (fun x => Criteria.price x T) := by
    unfold Criteria.price Criteria.transitionCost Criteria.replacementCost
    fun_prop
  exact (ht.tendsto _).comp hL

theorem response_tendsto {t : ℝ} {T : α → ℝ} (ha : 0 < a) (hL : Tendsto L l (𝓝 K))
    (hA : Tendsto A l (𝓝 a)) (hT : Tendsto T l (𝓝 t)) :
    Tendsto (fun i => responseCost (L i) (A i) (T i)) l (𝓝 (responseCost K a t)) := by
  have ht : Continuous (fun x : ℝ × ℝ => Criteria.price x.1 x.2 + x.2^2) := by
    unfold Criteria.price Criteria.transitionCost Criteria.replacementCost
    fun_prop
  exact ((ht.tendsto _).comp (hL.prodMk_nhds hT)).mul
    (((hA.add_const 1).const_mul 2).div hA ha.ne')

end Squeezing.GraphEnergy.Gaussian
