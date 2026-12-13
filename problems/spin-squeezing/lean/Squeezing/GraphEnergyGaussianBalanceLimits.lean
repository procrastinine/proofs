module

public import Squeezing.GraphEnergyGaussianBalanceWindow

@[expose] public section

/-!
# Convergence of graph moments at a varying temperature

The exact mean-energy temperature can be substituted into the graph
bound. In particular, polynomial convergence requires no quantitative
rate of approach to the limiting temperature.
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
variable {k : ℕ}


theorem price_limit (hn : Tendsto n atTop atTop)
    (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β)
    (hb : Tendsto b atTop (𝓝 β)) (hm : Tendsto M atTop (𝓝 m)) (h₀ : 0 < m)
    (h : Small n (fun i => rate (P i)) k) :
    Tendsto (fun i => priceMoment (P i) J Jz (b i) c (M i) k) atTop (𝓝 0) := by
  have ha := mul_pos hβ (sub_pos.mpr hj)
  have ht := hb.mul_const (J-Jz)
  have hs := graph_constant_limit hb hβ hz hj hc hm h₀
  have hr : ∀ᶠ i in atTop, 1 ≤ rate (P i) :=
    (hn.eventually (eventually_gt_atTop 0)).mono fun _ hi => rate_one hi _
  have hp := multiplier_tendsto (half_pos (mul_pos hβ (hz.trans_lt hj))) hc
    ((hb.mul_const J).div_const 2)
  have hw := test_limit hn hr h ha ht hs hp
  have he := (continuum_limit ht ha k).mul (step_tendsto hn)
  rw [mul_zero] at he
  have hh := hw.add he
  rw [zero_add] at hh
  exact hh

theorem moment_limit (hn : Tendsto n atTop atTop)
    (hr : ∀ᶠ i in atTop, Regular (P i) 0) (hg : ∀ᶠ i in atTop, Gap (P i) c)
    (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β)
    (hb : Tendsto b atTop (𝓝 β)) (hu : 4 < β*J)
    (h : Small n (fun i => rate (P i)) k)
    (f : ∀ i, (system J Jz (P i)).Frame) :
    Tendsto (fun i => moment (f i) (b i) k) atTop
      (𝓝 (TiltedSpin.gaussian (1/(β*(J-Jz))) k)) := by
  obtain ⟨m,M,_,h₀,hm,hM⟩ := phase_selection ((hb.mul_const J).div_const 2)
    (by linarith only [hu] : 2 < β*J/2)
  have hv := gaussian_limit (hb.mul_const (J-Jz)) (mul_pos hβ (sub_pos.mpr hj)) k
  have hs := price_limit hn hc hz hj hβ hb hm h₀ h
  have he : Tendsto (fun i => moment (f i) (b i) k -
      TiltedSpin.gaussian (1/(b i*(J-Jz))) k) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hs
    filter_upwards [hr,hg,hn.eventually (eventually_gt_atTop 0),
      hb.eventually_const_lt hβ,hM] with i hi hi' hn' hb' hm'
    exact graph_moment_error (f i) hi hi' hn' hc hb' hz hj hm'.1 hm'.2 k
  have hh := he.add hv
  rw [zero_add] at hh
  exact hh.congr fun _ => sub_add_cancel _ _

theorem all_moments (hn : Tendsto n atTop atTop)
    (hr : ∀ᶠ i in atTop, Regular (P i) 0) (hg : ∀ᶠ i in atTop, Gap (P i) c)
    (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β)
    (hb : Tendsto b atTop (𝓝 β)) (hu : 4 < β*J)
    (h : ∀ k, Small n (fun i => rate (P i)) k)
    (f : ∀ i, (system J Jz (P i)).Frame) (k : ℕ) :
    Tendsto (fun i => moment (f i) (b i) k) atTop
      (𝓝 (TiltedSpin.gaussian (1/(β*(J-Jz))) k)) :=
  moment_limit hn hr hg hc hz hj hβ hb hu (h k) f


end Squeezing.GraphEnergy.Gaussian.Balance
