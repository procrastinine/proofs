module

public import Squeezing.GraphEnergyGaussianBalancePhase

@[expose] public section

/-!
# Bounded constants at varying temperature

The coefficients of the finite estimates converge whenever the inverse
temperature and the ordered amplitude have positive limiting values.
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


theorem graph_constant_limit (hb : Tendsto b atTop (𝓝 β)) (hβ : 0 < β)
    (hz : 0 ≤ Jz) (hj : Jz < J) (hc : 0 < c)
    (hm : Tendsto M atTop (𝓝 m)) (h₀ : 0 < m) :
    Tendsto (fun i => graphConstant J Jz (b i) c (M i)) atTop
      (𝓝 (graphConstant J Jz β c m)) := by
  have hJ := hz.trans_lt hj
  have hu := half_pos (mul_pos hβ hJ)
  have ht := hb.mul_const (J-Jz)
  have hk := scaleCost_tendsto hj hβ hu hc hb
  have hs : Tendsto (fun i => torqueCost J Jz (b i) c) atTop
      (𝓝 (torqueCost J Jz β c)) :=
    WeightedTorque.prefactor_tendsto hj hu hc hb (limit_tendsto Jz hu hc hb)
  have hp : Tendsto (fun i => graphPrice J Jz (b i) c 1) atTop
      (𝓝 (graphPrice J Jz β c 1)) :=
    ((hb.div_const 2).mul (ht.div_const 2).rexp).mul ((hs.const_mul 4).mul_const _)
  have ha := mul_pos hβ (sub_pos.mpr hj)
  have h₂ := hm.pow 2
  have h₄ := hm.pow 4
  have he := (hp.pow 2).add (ht.rexp.mul
    (((tendsto_const_nhds (x:=(2:ℝ))).div h₂ (pow_pos h₀ _).ne').add
      (((tendsto_const_nhds (x:=(4:ℝ))).div h₄ (pow_pos h₀ _).ne').mul hk)))
  exact ((tendsto_const_nhds (x:=(4:ℝ))).div h₂ (pow_pos h₀ _).ne').mul
    ((hk.div h₂ (pow_pos h₀ _).ne').add
      (((((tendsto_const_nhds (x:=(1:ℝ))).div ht ha.ne').const_add 1).const_mul 4).mul he))

theorem gaussian_limit (h : Tendsto Θ atTop (𝓝 θ)) (ht : 0 < θ) (k : ℕ) :
    Tendsto (fun i => TiltedSpin.gaussian (1/Θ i) k) atTop (𝓝 (TiltedSpin.gaussian (1/θ) k)) := by
  induction k using Nat.twoStepInduction with
  | zero => simp only [TiltedSpin.gaussian]; exact tendsto_const_nhds
  | one => simp only [TiltedSpin.gaussian]; exact tendsto_const_nhds
  | more k ih _ =>
    simp only [TiltedSpin.gaussian]
    exact (((tendsto_const_nhds.div h ht.ne').const_mul _).mul ih)

theorem moment_bound_limit (h : Tendsto Θ atTop (𝓝 θ)) (ht : 0 < θ) (k : ℕ) :
    Tendsto (fun i => momentBound (Θ i) k) atTop (𝓝 (momentBound θ k)) := by
  induction k with
  | zero => simp only [momentBound]; exact tendsto_const_nhds
  | succ k ih =>
    simp only [momentBound]
    exact ((((((tendsto_const_nhds.div h ht.ne').const_add 1).mul_const _).mul ih).add_const
      _).const_mul 2)

theorem continuum_limit (h : Tendsto Θ atTop (𝓝 θ)) (ht : 0 < θ) (k : ℕ) :
    Tendsto (fun i => continuumCost (Θ i) k) atTop (𝓝 (continuumCost θ k)) := by
  induction k using Nat.twoStepInduction with
  | zero => simp only [continuumCost]; exact tendsto_const_nhds
  | one => simp only [continuumCost]; exact tendsto_const_nhds
  | more k ih _ =>
    have hc : Tendsto (fun i => localCost (Θ i) k) atTop (𝓝 (localCost θ k)) :=
      (((h.rexp.const_add 1).mul (h.pow 2)).add (h.div_const 2)).const_add _
    have hr := (hc.add ((h.rexp.const_add 1).mul_const 4)).mul (moment_bound_limit h ht (k+3))
    exact (hr.add (ih.const_mul ((k:ℝ)+1))).div h ht.ne'


end Squeezing.GraphEnergy.Gaussian.Balance
