module

public import Squeezing.GraphEnergyGaussianBalanceReadout
public import Squeezing.GraphEnergyGaussianBalanceSpinLength

@[expose] public section

/-!
# Physical susceptibility and total spin readout

At the ordered temperatures considered here the Gibbs susceptibility
approaches the reciprocal of the angular drift coefficient. Even
after resolving total spin the conditional variance has the same
limit in mean absolute error. No energy eigenbasis appears in the
statements for these observables.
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

theorem shifted_moment_limit (hn : Tendsto n atTop atTop)
    (hr : ∀ᶠ i in atTop, Regular (P i) 0) (hg : ∀ᶠ i in atTop, Gap (P i) c)
    (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β)
    (hb : Tendsto b atTop (𝓝 β)) (hu : 4 < β*J)
    (h : Small n (fun i => rate (P i)) k)
    (f : ∀ i, (system J Jz (P i)).Frame) :
    Tendsto (fun i => moment (f i) (b i) (k+2)) atTop
      (𝓝 (TiltedSpin.gaussian (1/(β*(J-Jz))) (k+2))) := by
  have hs := shifted_conditional_limit hn hr hg hc hz hj hβ hb hu h f
    (fun i => trivial (system J Jz (P i)))
  let z := TiltedSpin.gaussian (1/(β*(J-Jz))) (k+2)
  have hv : Tendsto (fun i => moment (f i) (b i) (k+2) - z) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine hs.congr fun i => ?_
    have hf := spin_lattice (f i) rfl
    simp [Resolution.loss,trivial_weight hf,trivial_conditional hf,z]
  have hh := hv.add_const z
  rw [zero_add] at hh
  exact hh.congr fun _ => sub_add_cancel _ _

theorem normalized_variance (hn : Tendsto n atTop atTop)
    (hr : ∀ᶠ i in atTop, Regular (P i) 0) (hg : ∀ᶠ i in atTop, Gap (P i) c)
    (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β)
    (hb : Tendsto b atTop (𝓝 β)) (hu : 4 < β*J)
    (h : Tendsto (fun i => rate (P i)^2/n i) atTop (𝓝 0)) :
    Tendsto (fun i =>
      (gibbs (xxz 0 J Jz (P i)) ((jz (n i))^2) (b i) -
        gibbs (xxz 0 J Jz (P i)) (jz (n i)) (b i)^2)/(n i)) atTop
          (𝓝 (1/(β*(J-Jz)))) := by
  let f := fun i => (system J Jz (P i)).frame
  have hs := conditional_variance_limit hn hr hg hc hz hj hβ hb hu h f
    (fun i => trivial (system J Jz (P i)))
  let z := 1/(β*(J-Jz))
  have hv : Tendsto (fun i =>
      (gibbs (xxz 0 J Jz (P i)) ((jz (n i))^2) (b i) -
        gibbs (xxz 0 J Jz (P i)) (jz (n i)) (b i)^2)/(n i) - z) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine hs.congr fun i => ?_
    have hf := spin_lattice (f i) rfl
    have hw : gibbs (system J Jz (P i)).H 1 (b i) = 1 := by
      simpa only [Resolution.weight,trivial,one_mul] using trivial_weight hf (b i)
    simp only [Fintype.sum_unique,Resolution.readout_variance _ hf,trivial_weight hf]
    rw [show (system J Jz (P i)).H = xxz 0 J Jz (P i) from rfl] at hw
    simp [trivial,readoutVariance,hw,
      show (system J Jz (P i)).H = xxz 0 J Jz (P i) from rfl,
      show (system J Jz (P i)).Q = jz (n i) from rfl,z]
  have hh := hv.add_const z
  rw [zero_add] at hh
  exact hh.congr fun _ => sub_add_cancel _ _

theorem susceptibility (hn : Tendsto n atTop atTop)
    (hr : ∀ᶠ i in atTop, Regular (P i) 0) (hg : ∀ᶠ i in atTop, Gap (P i) c)
    (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β)
    (hb : Tendsto b atTop (𝓝 β)) (hu : 4 < β*J)
    (h : Tendsto (fun i => rate (P i)^2/n i) atTop (𝓝 0)) :
    Tendsto (fun i => b i *
      (gibbs (xxz 0 J Jz (P i)) ((jz (n i))^2) (b i) -
        gibbs (xxz 0 J Jz (P i)) (jz (n i)) (b i)^2)/(n i)) atTop
          (𝓝 (1/(J-Jz))) := by
  have hs := hb.mul (normalized_variance hn hr hg hc hz hj hβ hb hu h)
  rw [show β*(1/(β*(J-Jz))) = 1/(J-Jz) by field_simp] at hs
  exact hs.congr fun _ => (mul_div_assoc _ _ _).symm

theorem spin_length_variance (hn : Tendsto n atTop atTop)
    (hr : ∀ᶠ i in atTop, Regular (P i) 0) (hg : ∀ᶠ i in atTop, Gap (P i) c)
    (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β)
    (hb : Tendsto b atTop (𝓝 β)) (hu : 4 < β*J)
    (h : Tendsto (fun i => rate (P i)^2/n i) atTop (𝓝 0)) :
    Tendsto (fun i => ∑ l : Fin (n i+1),
      gibbs (xxz 0 J Jz (P i)) (GraphSpin.P (n i) l.val) (b i) *
        |readoutVariance (xxz 0 J Jz (P i)) (jz (n i)) (GraphSpin.P (n i) l.val) (b i) -
          1/(β*(J-Jz))|) atTop (𝓝 0) := by
  let f := fun i => (system J Jz (P i)).frame
  have hs := conditional_variance_limit hn hr hg hc hz hj hβ hb hu h f
    (fun i => graphLength J Jz (P i))
  refine hs.congr fun i => ?_
  have hf := spin_lattice (f i) rfl
  simp only [Resolution.readout_variance _ hf,Resolution.weight,graphLength,spinLength,
    GraphSpin.P_idem,show (system J Jz (P i)).H = xxz 0 J Jz (P i) from rfl,
    show (system J Jz (P i)).Q = jz (n i) from rfl]


end Squeezing.GraphEnergy.Gaussian.Balance
