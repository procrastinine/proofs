module

public import Squeezing.GraphEnergyGaussianBalanceConditional
public import Squeezing.GraphEnergyGaussianBalanceSpinLength

@[expose] public section

/-!
# Independence of the charge asymptotically

The extra measurement may change with the volume and have an arbitrary
finite number of outcomes. Conditional moments approach the same Gaussian
moments in mean absolute error. The result applies to measuring the full
spin length, with no coarsening of the spin sectors.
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

theorem joint_weighted_limit (hn : Tendsto n atTop atTop)
    (hr : ∀ᶠ i in atTop, Regular (P i) 0) (hg : ∀ᶠ i in atTop, Gap (P i) c)
    (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β)
    (hb : Tendsto b atTop (𝓝 β)) (hu : 4 < β*J)
    (h : Small n (fun i => rate (P i)) k)
    (f : ∀ i, (system J Jz (P i)).Frame)
    (s : ∀ i, Resolution (system J Jz (P i)) (ι i)) :
    Tendsto (fun i => (s i).weighted (f i) (b i) (J-Jz) k) atTop (𝓝 0) := by
  obtain ⟨m,M,_,h₀,hm,hM⟩ := phase_selection ((hb.mul_const J).div_const 2)
    (by linarith only [hu] : 2 < β*J/2)
  have ha := mul_pos hβ (sub_pos.mpr hj)
  have hR : ∀ᶠ i in atTop, 1 ≤ rate (P i) :=
    (hn.eventually (eventually_gt_atTop 0)).mono fun _ hi => rate_one hi _
  have hp := multiplier_tendsto (half_pos (mul_pos hβ (hz.trans_lt hj))) hc
    ((hb.mul_const J).div_const 2)
  have hw := test_limit hn hR h ha (hb.mul_const (J-Jz))
    (graph_constant_limit hb hβ hz hj hc hm h₀) hp
  refine squeeze_zero' (Eventually.of_forall fun _ => Resolution.weighted_nonneg _ _ _ _ _) ?_ hw
  filter_upwards [hr,hg,hn.eventually (eventually_gt_atTop 0),
    hb.eventually_const_lt hβ,hM] with i hi hi' hn' hb' hm'
  exact joint_graph_weighted (s i) (f i) hi hi' hn' hc hb' hz hj hm'.1 hm'.2 k

theorem conditional_limit (hn : Tendsto n atTop atTop)
    (hr : ∀ᶠ i in atTop, Regular (P i) 0) (hg : ∀ᶠ i in atTop, Gap (P i) c)
    (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β)
    (hb : Tendsto b atTop (𝓝 β)) (hu : 4 < β*J)
    (h : Small n (fun i => rate (P i)) k)
    (f : ∀ i, (system J Jz (P i)).Frame)
    (s : ∀ i, Resolution (system J Jz (P i)) (ι i)) :
    Tendsto (fun i => (s i).loss (f i) (b i) k
      (TiltedSpin.gaussian (1/(β*(J-Jz))) k)) atTop (𝓝 0) := by
  obtain ⟨m,M,_,h₀,hm,hM⟩ := phase_selection ((hb.mul_const J).div_const 2)
    (by linarith only [hu] : 2 < β*J/2)
  have hv := gaussian_limit (hb.mul_const (J-Jz)) (mul_pos hβ (sub_pos.mpr hj)) k
  have hs := price_limit hn hc hz hj hβ hb hm h₀ h
  have he := hs.add (hv.sub_const (TiltedSpin.gaussian (1/(β*(J-Jz))) k)).abs
  rw [sub_self,abs_zero,zero_add] at he
  refine squeeze_zero' (Eventually.of_forall fun i =>
    (s i).loss_nonneg (spin_lattice (f i) rfl) _ _ _) ?_ he
  filter_upwards [hr,hg,hn.eventually (eventually_gt_atTop 0),
    hb.eventually_const_lt hβ,hM] with i hi hi' hn' hb' hm'
  exact ((s i).loss_shift (spin_lattice (f i) rfl) _ _ _ _).trans
    (add_le_add (joint_graph_conditional (s i) (f i) hi hi' hn' hc hb' hz hj hm'.1 hm'.2 k) le_rfl)

theorem spin_length_conditional (hn : Tendsto n atTop atTop)
    (hr : ∀ᶠ i in atTop, Regular (P i) 0) (hg : ∀ᶠ i in atTop, Gap (P i) c)
    (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β)
    (hb : Tendsto b atTop (𝓝 β)) (hu : 4 < β*J)
    (h : Small n (fun i => rate (P i)) k)
    (f : ∀ i, (system J Jz (P i)).Frame) :
    Tendsto (fun i => (graphLength J Jz (P i)).loss (f i) (b i) k
      (TiltedSpin.gaussian (1/(β*(J-Jz))) k)) atTop (𝓝 0) :=
  conditional_limit hn hr hg hc hz hj hβ hb hu h f (fun i => graphLength J Jz (P i))


end Squeezing.GraphEnergy.Gaussian.Balance
