module

public import Squeezing.GraphEnergyGaussianBalanceSecondConstants

@[expose] public section

/-!
# Gaussian conditional moments on the larger graph window

For degree k+2 the hypothesis is now that the (k+4)-th power of
the graph rate is small compared with the square of the volume.
In particular the mean-square charge requires only a graph rate
that is small compared with the square root of the volume.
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


variable {k : ℕ} {ι : ℕ → Type} [∀ i, Fintype (ι i)]

theorem shifted_cost_limit (hn : Tendsto n atTop atTop) (hb : Tendsto b atTop (𝓝 β)) (hβ : 0 < β)
    (hz : 0 ≤ Jz) (hj : Jz < J) (hc : 0 < c)
    (hm : Tendsto M atTop (𝓝 m)) (h₀ : 0 < m)
    (h : Small n (fun i => rate (P i)) k) :
    Tendsto (fun i => shiftedGraphCost (P i) J Jz (b i) c (M i) k) atTop (𝓝 0) := by
  have ht := hb.mul_const (J-Jz)
  have ha := mul_pos hβ (sub_pos.mpr hj)
  have hd := multiplier_tendsto (half_pos (mul_pos hβ (hz.trans_lt hj))) hc
    ((hb.mul_const J).div_const 2)
  have hr : ∀ᶠ i in atTop, 1 ≤ rate (P i) :=
    (hn.eventually (eventually_gt_atTop 0)).mono fun _ hi => rate_one hi _
  have hx := (graph_constant_limit hb hβ hz hj hc hm h₀).mul (h.base hr)
  rw [mul_zero] at hx
  have hv := (((moment_bound_limit ht ha (k+2)).mul hx).sqrt.const_mul 2)
  rw [mul_zero,Real.sqrt_zero,mul_zero] at hv
  have hw := ((hd.abs.add_const (k:ℝ)).add_const 1).div
    ((ht.div_const 2).div_const 2) (half_pos (half_pos ha)).ne'
  have hs := h.scaled hr hw (second_constant_limit hb hβ hz hj hc hm h₀) (by positivity)
  have hd' := ((tendsto_const_nhds (x:=(2:ℝ))).div
    (ht.div_const 2) (half_pos ha).ne').div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  have hh := (hv.add hs).add hd'
  rw [zero_add,zero_add] at hh
  exact hh

theorem shifted_weighted_limit (hn : Tendsto n atTop atTop)
    (hr : ∀ᶠ i in atTop, Regular (P i) 0) (hg : ∀ᶠ i in atTop, Gap (P i) c)
    (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β)
    (hb : Tendsto b atTop (𝓝 β)) (hu : 4 < β*J)
    (h : Small n (fun i => rate (P i)) k)
    (f : ∀ i, (system J Jz (P i)).Frame)
    (s : ∀ i, Resolution (system J Jz (P i)) (ι i)) :
    Tendsto (fun i => (s i).weighted (f i) (b i) (J-Jz) (k+2)) atTop (𝓝 0) := by
  obtain ⟨m,M,_,h₀,hm,hM⟩ := phase_selection ((hb.mul_const J).div_const 2)
    (by linarith only [hu] : 2 < β*J/2)
  have hw := shifted_cost_limit hn hb hβ hz hj hc hm h₀ h
  refine squeeze_zero' (Eventually.of_forall fun _ => Resolution.weighted_nonneg _ _ _ _ _) ?_ hw
  filter_upwards [hr,hg,hn.eventually (eventually_gt_atTop 0),
    hb.eventually_const_lt hβ,hM] with i hi hi' hn' hb' hm'
  exact joint_graph_shifted (s i) (f i) hi hi' hn' hc hb' hz hj hm'.1 hm'.2 k

theorem shifted_conditional_limit (hn : Tendsto n atTop atTop)
    (hr : ∀ᶠ i in atTop, Regular (P i) 0) (hg : ∀ᶠ i in atTop, Gap (P i) c)
    (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β)
    (hb : Tendsto b atTop (𝓝 β)) (hu : 4 < β*J)
    (h : Small n (fun i => rate (P i)) k)
    (f : ∀ i, (system J Jz (P i)).Frame)
    (s : ∀ i, Resolution (system J Jz (P i)) (ι i)) :
    Tendsto (fun i => (s i).loss (f i) (b i) (k+2)
      (TiltedSpin.gaussian (1/(β*(J-Jz))) (k+2))) atTop (𝓝 0) := by
  obtain ⟨m,M,_,h₀,hm,hM⟩ := phase_selection ((hb.mul_const J).div_const 2)
    (by linarith only [hu] : 2 < β*J/2)
  have ht := hb.mul_const (J-Jz)
  have ha := mul_pos hβ (sub_pos.mpr hj)
  have hv := gaussian_limit ht ha (k+2)
  have hs := shifted_cost_limit hn hb hβ hz hj hc hm h₀ h
  have hw := (continuum_limit ht ha (k+2)).mul (step_tendsto hn)
  have he := (hs.add hw).add (hv.sub_const (TiltedSpin.gaussian (1/(β*(J-Jz))) (k+2))).abs
  rw [mul_zero,zero_add,sub_self,abs_zero,zero_add] at he
  refine squeeze_zero' (Eventually.of_forall fun i =>
    (s i).loss_nonneg (spin_lattice (f i) rfl) _ _ _) ?_ he
  filter_upwards [hr,hg,hn.eventually (eventually_gt_atTop 0),
    hb.eventually_const_lt hβ,hM] with i hi hi' hn' hb' hm'
  exact ((s i).loss_shift (spin_lattice (f i) rfl) _ _ _ _).trans
    (add_le_add (joint_graph_shifted_conditional (s i) (f i) hi hi' hn' hc hb' hz hj hm'.1 hm'.2 k)
      le_rfl)


end Squeezing.GraphEnergy.Gaussian.Balance
