module

public import Squeezing.GraphEnergyGaussianBalanceShifted

@[expose] public section

/-!
# Stability of charge-weighted comparison constants

When temperature and the ordered magnetization tend to positive
limits all constants in the improved estimate also converge.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian.Balance
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

variable {n : ℕ → ℕ} {P : ∀ k, Mat (n k)} {J Jz β c u m θ D K : ℝ}
  {b U M Θ L R A : ℕ → ℝ}


theorem stiffness_limit (h : Tendsto Θ atTop (𝓝 θ)) :
    Tendsto (fun i => stiffness (Θ i)) atTop (𝓝 (stiffness θ)) :=
  ((h.neg.rexp.mul h).pow 2).div_const 8

theorem allowance_limit (h : Tendsto Θ atTop (𝓝 θ)) :
    Tendsto (fun i => allowance (Θ i)) atTop (𝓝 (allowance θ)) :=
  (stiffness_limit h).add ((h.rexp.mul h).div_const 2)

theorem energy_constant_limit (hb : Tendsto b atTop (𝓝 β)) (hβ : 0 < β)
    (hz : 0 ≤ Jz) (hj : Jz < J) (hc : 0 < c)
    (hm : Tendsto M atTop (𝓝 m)) (h₀ : 0 < m) :
    Tendsto (fun i => energyCost (b i*(J-Jz)) (M i)
      (graphPrice J Jz (b i) c 1) (scaleCost J Jz (b i) c)) atTop
      (𝓝 (energyCost (β*(J-Jz)) m (graphPrice J Jz β c 1) (scaleCost J Jz β c))) := by
  have hu := half_pos (mul_pos hβ (hz.trans_lt hj))
  have ht := hb.mul_const (J-Jz)
  have hk := scaleCost_tendsto hj hβ hu hc hb
  have hs : Tendsto (fun i => torqueCost J Jz (b i) c) atTop
      (𝓝 (torqueCost J Jz β c)) :=
    WeightedTorque.prefactor_tendsto hj hu hc hb (limit_tendsto Jz hu hc hb)
  have hp : Tendsto (fun i => graphPrice J Jz (b i) c 1) atTop
      (𝓝 (graphPrice J Jz β c 1)) :=
    ((hb.div_const 2).mul (ht.div_const 2).rexp).mul ((hs.const_mul 4).mul_const _)
  exact (hp.pow 2).add (ht.rexp.mul
    (((tendsto_const_nhds (x:=(2:ℝ))).div (hm.pow 2) (pow_pos h₀ _).ne').add
      (((tendsto_const_nhds (x:=(4:ℝ))).div (hm.pow 4) (pow_pos h₀ _).ne').mul hk)))

theorem second_constant_limit (hb : Tendsto b atTop (𝓝 β)) (hβ : 0 < β)
    (hz : 0 ≤ Jz) (hj : Jz < J) (hc : 0 < c)
    (hm : Tendsto M atTop (𝓝 m)) (h₀ : 0 < m) :
    Tendsto (fun i => secondConstant J Jz (b i) c (M i)) atTop
      (𝓝 (secondConstant J Jz β c m)) := by
  have hu := half_pos (mul_pos hβ (hz.trans_lt hj))
  have ht := hb.mul_const (J-Jz)
  have ha := mul_pos hβ (sub_pos.mpr hj)
  have hk := scaleCost_tendsto hj hβ hu hc hb
  have hd := multiplier_tendsto hu hc ((hb.mul_const J).div_const 2)
  have he := energy_constant_limit hb hβ hz hj hc hm h₀
  have hg := graph_constant_limit hb hβ hz hj hc hm h₀
  have h₂ := hm.pow 2
  have h₁ := (sq_pos_of_pos h₀).ne'
  have h₃ := ((he.const_mul 2).add ((allowance_limit ht).mul
    (((hk.div h₂ h₁).add (h₂.mul hg)).const_mul 2))).div (stiffness_limit ht)
      (stiffness_pos ha).ne'
  have h₄ := ((hd.abs.add_const (↑(2:ℕ):ℝ)).add_const 1).div
    (ht.div_const 2) (half_pos ha).ne'
  exact ((tendsto_const_nhds (x:=(2:ℝ))).div h₂ h₁).mul
    ((((h₄.mul hk).div h₂ h₁).add_const 1).add h₃)


end Squeezing.GraphEnergy.Gaussian.Balance
