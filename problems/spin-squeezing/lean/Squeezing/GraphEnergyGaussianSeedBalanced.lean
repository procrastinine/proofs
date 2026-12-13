module

public import Squeezing.GraphEnergyGaussianSeedCanonical
public import Squeezing.GraphEnergyGaussianSeedMotion

@[expose] public section

/-!
# Centered physical squeezing on the easy-plane graph family

A random half turn after orientation centers both transverse means.
The same state works throughout the early time window. In particular
the unmodified linear combination of the two physical transverse spins
is exactly perpendicular to the mean at each observation time.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

variable {n : ℕ → ℕ} {P : ∀ k, Mat (n k)} {b t : ℕ → ℝ} {J Jz m β c : ℝ}


theorem reflection {N : ℕ} (P : Mat N) (J Jz : ℝ) :
    Commute (DiffuseSpin.reflect N) (xxz 0 J Jz P) := by
  rw [DiffuseSpin.ferro_system]
  exact ContinuousLinearMap.ext (DiffuseSpin.system_reflection (DiffuseSpin.iso_rot _ _) _)

theorem canonical_squeezing (hn : Tendsto n atTop atTop)
    (hr : ∀ᶠ k in atTop, Regular (P k) 0) (hg : ∀ᶠ k in atTop, Gap (P k) c)
    (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β)
    (hm : Phase (β*J/2) m) (h₀ : 0 < m)
    (hf : Tendsto (fun k => frob (P k) / Real.sqrt (n k)) atTop (𝓝 0))
    (hp : ∀ k, 0 < n k) :
    let s := spin P hn hp hβ hj h₀
    let σ := Seed.canonical s
    Seed.Centered s σ ∧ Seed.Unsqueezed s σ ∧
    ∀ t : ℕ → ℝ, Tendsto t atTop atTop →
      Tendsto (fun i => t i/Real.sqrt (n i)) atTop (𝓝 0) →
      Seed.Squeezes s σ t ∧
      Tendsto (fun i => mean (Seed.measured s σ t i) (jx (n i))/n i) atTop (𝓝 m) ∧
      Tendsto (fun i => prepared (Seed.measured s σ t i)
        ((step (n i):ℂ) • trial (n i) ((J-Jz)⁻¹/(m*t i)))) atTop (𝓝 0) := by
  let s := spin P hn hp hβ hj h₀
  have ho : s.Order := spin_order hn hr hg hc hz hj hβ hm h₀ hf hp
  have w := Seed.canonical_centered ho (fun _ => reflection _ _ _)
  have hs := (spin_rotation hn hr hg hc hz hj hβ hm h₀ hf hp).2.2
  exact ⟨w,w.unsqueezed ho,fun _ => w.physical ho hs⟩


end Squeezing.GraphEnergy.Gaussian
