module

public import Squeezing.GraphEnergyGaussianBalanceMultiplicity
public import Squeezing.GraphEnergyGaussianBalanceSecondConstants

@[expose] public section

/-!
# Asymptotic independence in the spin commutant

The spin commutant may have arbitrary dimension and the contraction
used to test the state on it may be chosen after reading the charge.
Under the same diffuse graph condition the trace-distance error for
this operation tends to zero, even with a quadratic charge weight.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian.Balance
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

open Finset
variable {n : ℕ → ℕ} {P : ∀ k, Mat (n k)} {J Jz β c u m θ D K : ℝ}
  {b U M Θ L R A : ℕ → ℝ}


theorem adaptive_constant_limit (hb : Tendsto b atTop (𝓝 β)) (hβ : 0 < β)
    (hz : 0 ≤ Jz) (hj : Jz < J) (hc : 0 < c)
    (hm : Tendsto M atTop (𝓝 m)) (h₀ : 0 < m) :
    Tendsto (fun i => adaptiveConstant J Jz (b i) c (M i)) atTop
      (𝓝 (adaptiveConstant J Jz β c m)) := by
  have hu := half_pos (mul_pos hβ (hz.trans_lt hj))
  have ht := hb.mul_const (J-Jz)
  have ha := mul_pos hβ (sub_pos.mpr hj)
  have hk := scaleCost_tendsto hj hβ hu hc hb
  have hd := multiplier_tendsto hu hc ((hb.mul_const J).div_const 2)
  have he := energy_constant_limit hb hβ hz hj hc hm h₀
  have hg := graph_constant_limit hb hβ hz hj hc hm h₀
  have h₂ := hm.pow 2
  have h₁ := (sq_pos_of_pos h₀).ne'
  have hl := (((((tendsto_const_nhds (x:=(1:ℝ))).div ht ha.ne').const_add 1).const_mul 8).mul
    he).add (((hk.div h₂ h₁).add (h₂.mul hg)).const_mul 2)
  have h₃ := ((he.const_mul 2).add ((allowance_limit ht).mul (hl.const_mul 2))).div
    (stiffness_limit ht) (stiffness_pos ha).ne'
  have h₄ := ((hd.abs.add_const (↑(2:ℕ):ℝ)).add_const 1).div
    (ht.div_const 2) (half_pos ha).ne'
  exact ((tendsto_const_nhds (x:=(2:ℝ))).div h₂ h₁).mul
    (((hk.div h₂ h₁).add (((h₄.mul hk).div h₂ h₁).add_const 1)).add
      ((hl.const_mul 2).add h₃))

theorem commutant_limit (hn : Tendsto n atTop atTop)
    (hr : ∀ᶠ i in atTop, Regular (P i) 0) (hg : ∀ᶠ i in atTop, Gap (P i) c)
    (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β)
    (hb : Tendsto b atTop (𝓝 β)) (hu : 4 < β*J)
    (h : Tendsto (fun i => rate (P i)^2 / (n i:ℝ)) atTop (𝓝 0))
    (f : ∀ i, (system J Jz (P i)).Frame) :
    Tendsto (fun i => ∑ j ∈ range (n i+1), (1+coordinate (n i) j^2)*
      commutantDistance (f i) (b i) (J-Jz) j) atTop (𝓝 0) := by
  obtain ⟨m,M,_,h₀,hm,hM⟩ := phase_selection ((hb.mul_const J).div_const 2)
    (by linarith only [hu] : 2 < β*J/2)
  have hd := (adaptive_constant_limit hb hβ hz hj hc hm h₀).mul h
  rw [mul_zero] at hd
  have hk := (moment_bound_limit (hb.mul_const (J-Jz)) (mul_pos hβ (sub_pos.mpr hj)) 1).const_add 1
  have he := hd.add ((hk.mul hd).sqrt.const_mul 2)
  rw [mul_zero,Real.sqrt_zero,mul_zero,add_zero] at he
  refine squeeze_zero' (Eventually.of_forall fun i => sum_nonneg fun j _ =>
    mul_nonneg (by positivity) (commutant_nonneg _ _ _ _)) ?_ he
  filter_upwards [hr,hg,hn.eventually (eventually_gt_atTop 0),
    hb.eventually_const_lt hβ,hM] with i hi hi' hn' hb' hm'
  exact commutant_graph (f i) hi hi' hn' hc hb' hz hj hm'.1 hm'.2

theorem multiplicity_limit (hn : Tendsto n atTop atTop)
    (hr : ∀ᶠ i in atTop, Regular (P i) 0) (hg : ∀ᶠ i in atTop, Gap (P i) c)
    (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β)
    (hb : Tendsto b atTop (𝓝 β)) (hu : 4 < β*J)
    (h : Tendsto (fun i => rate (P i)^2 / (n i:ℝ)) atTop (𝓝 0))
    (f : ∀ i, (system J Jz (P i)).Frame) :
    Tendsto (fun i => ∑ j ∈ range (n i+1), (1+coordinate (n i) j^2)*
      multiplicityDistance (f i) (b i) j) atTop (𝓝 0) := by
  have ht := (commutant_limit hn hr hg hc hz hj hβ hb hu h f).const_mul 2
  rw [mul_zero] at ht
  refine squeeze_zero (fun i => sum_nonneg fun j _ =>
    mul_nonneg (by positivity) (multiplicity_nonneg _ _ _)) ?_ ht
  intro i
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (multiplicity_le (spin_lattice (f i) rfl) (b i) (J-Jz) j) (by positivity)


end Squeezing.GraphEnergy.Gaussian.Balance
