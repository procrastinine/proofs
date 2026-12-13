module

public import Squeezing.GraphEnergyGaussianSeedPolar

@[expose] public section

/-!
# Measured crossover and dephasing

At the rotation time scale the mean polarization along x has a Gaussian
profile. Further along, while the accumulated graph torque still vanishes,
both in-plane components per site converge to zero. The charge statistics
stay fixed for arbitrary times.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

variable {n : ℕ → ℕ} {P : ∀ k, Mat (n k)} {b t : ℕ → ℝ} {J Jz m β c : ℝ}

theorem observed_axial (hn : Tendsto n atTop atTop)
    (hr : ∀ᶠ k in atTop, Regular (P k) 0) (hg : ∀ᶠ k in atTop, Gap (P k) c)
    (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β)
    (hm : Phase (β*J/2) m) (h₀ : 0 < m)
    (hf : Tendsto (fun k => frob (P k) / Real.sqrt (n k)) atTop (𝓝 0))
    (hp : ∀ i, 0 < n i) (hb : Tendsto b atTop (𝓝 β)) (t : ℕ → ℝ) :
    let σ := observed J Jz P hp b t
    Tendsto (fun i => mean (σ i) (jz (n i))/Real.sqrt (n i)) atTop (𝓝 0) ∧
    Tendsto (fun i => mean (σ i) ((jz (n i))^2)/n i) atTop (𝓝 (1/(β*(J-Jz)))) := by
  have hu : 4 < β*J := by linarith only [hm.ordered_iff.mp h₀]
  have h := ordered hn hr hg hc hz hj hβ hb hu hf
  constructor
  · refine h.centered.congr fun i => ?_
    rw [observed,after_mean,Velocity.translate_unchanged (ferro_symm _ _ _) (conserved _ _ _),
      purified,Seed.spin_fixed (ferro_symm _ _ _) (hp i) (b i) (Commute.refl _),
      div_eq_mul_inv,mul_comm]
    rfl
  refine h.second.congr fun i => ?_
  rw [observed,after_mean,
    Velocity.translate_unchanged (ferro_symm _ _ _) ((conserved _ _ _).pow_right 2),
    purified,Seed.spin_fixed (ferro_symm _ _ _) (hp i) (b i) ((Commute.refl _).pow_right 2)]
  rfl

theorem observed_crossover (hn : Tendsto n atTop atTop)
    (hr : ∀ᶠ k in atTop, Regular (P k) 0) (hg : ∀ᶠ k in atTop, Gap (P k) c)
    (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β)
    (hm : Phase (β*J/2) m) (h₀ : 0 < m)
    (hf : Tendsto (fun k => frob (P k) / Real.sqrt (n k)) atTop (𝓝 0))
    (hp : ∀ i, 0 < n i) (hb : Tendsto b atTop (𝓝 β))
    {τ : ℝ} (ht : Tendsto (fun i => t i/Real.sqrt (n i)) atTop (𝓝 τ)) :
    let σ := observed J Jz P hp b t
    Tendsto (fun i => mean (σ i) (jx (n i))/n i) atTop
      (𝓝 (m * Real.exp (-(J-Jz)*τ^2/(2*β)))) ∧
    Tendsto (fun i => mean (σ i) (jy (n i))/n i) atTop (𝓝 0) :=
  measured_polarization (diffuse_of_frob hn hr hg hc hf) hc hz hj hβ hm h₀ hp hb
    (crossover hn hr hg hc hz hj hβ hm h₀ hf hb ht).1.1

theorem observed_dephasing (hn : Tendsto n atTop atTop)
    (hr : ∀ᶠ k in atTop, Regular (P k) 0) (hg : ∀ᶠ k in atTop, Gap (P k) c)
    (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β)
    (hm : Phase (β*J/2) m) (h₀ : 0 < m)
    (hf : Tendsto (fun k => frob (P k) / Real.sqrt (n k)) atTop (𝓝 0))
    (hp : ∀ i, 0 < n i) (hb : Tendsto b atTop (𝓝 β))
    (hw : Tendsto (fun i => |t i| * rate (P i)/n i) atTop (𝓝 0))
    (ht : Tendsto (fun i => |t i| / Real.sqrt (n i)) atTop atTop) :
    let σ := observed J Jz P hp b t
    Tendsto (fun i => mean (σ i) (jx (n i))/n i) atTop (𝓝 0) ∧
    Tendsto (fun i => mean (σ i) (jy (n i))/n i) atTop (𝓝 0) := by
  have hh := measured_polarization (diffuse_of_frob hn hr hg hc hf) hc hz hj hβ hm h₀ hp hb
    (z:=0) (t:=t) (by rw [Complex.ofReal_zero]
                      exact (dephasing hn hr hg hc hz hj hβ hm h₀ hf hb hw ht).1.1)
  simpa only [mul_zero] using hh


end Squeezing.GraphEnergy.Gaussian
