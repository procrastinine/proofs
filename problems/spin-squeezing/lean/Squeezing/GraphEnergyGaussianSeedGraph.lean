module

public import Squeezing.GraphEnergyGaussianSeedWindow

@[expose] public section

/-!
# Squeezing with exact Gibbs twirl on easy-plane graphs

The explicit ensemble made by measuring a purifying copy works for every
diverging time below the square root of volume. The same conclusion holds
for every other ensemble with the same invariant statistics, saturated
polarization along x and extensive initial second moment along y.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

variable {n : ℕ → ℕ} {P : ∀ k, Mat (n k)} {b t : ℕ → ℝ} {J Jz m β c : ℝ}


theorem reference_squeezing (hn : Tendsto n atTop atTop)
    (hr : ∀ᶠ k in atTop, Regular (P k) 0) (hg : ∀ᶠ k in atTop, Gap (P k) c)
    (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β)
    (hm : Phase (β*J/2) m) (h₀ : 0 < m)
    (hf : Tendsto (fun k => frob (P k) / Real.sqrt (n k)) atTop (𝓝 0)) (hp : ∀ k, 0 < n k)
    (σ : ∀ i, Op (n i)) (w : Seed.Twirl (spin P hn hp hβ hj h₀) σ)
    (hx : Tendsto (fun i => mean (σ i) (jx (n i))/n i) atTop (𝓝 m))
    (hy : ∃ D, ∀ᶠ i in atTop, prepared (σ i) (jy (n i)) ≤ D * Real.sqrt (n i)) :
    let s := spin P hn hp hβ hj h₀
    Seed.Unsqueezed s σ ∧
    ∀ t : ℕ → ℝ, Tendsto t atTop atTop →
      Tendsto (fun i => t i/Real.sqrt (n i)) atTop (𝓝 0) →
      Seed.Squeezes s σ t ∧
      Tendsto (fun i => mean (Seed.measured s σ t i) (jx (n i))/n i) atTop (𝓝 m) ∧
      Tendsto (fun i => prepared (Seed.measured s σ t i)
        ((step (n i):ℂ) • trial (n i) ((J-Jz)⁻¹/(m*t i)))) atTop (𝓝 0) := by
  let s := spin P hn hp hβ hj h₀
  have ho : s.Order := spin_order hn hr hg hc hz hj hβ hm h₀ hf hp
  have hr' : Seed.Reference s σ := ⟨w,(w.center_iff ho).mpr hx,hy⟩
  have hs := (spin_rotation hn hr hg hc hz hj hβ hm h₀ hf hp).2.2
  exact ⟨hr'.unsqueezed ho,fun _ => hr'.physical ho hs⟩

theorem purified_squeezing (hn : Tendsto n atTop atTop)
    (hr : ∀ᶠ k in atTop, Regular (P k) 0) (hg : ∀ᶠ k in atTop, Gap (P k) c)
    (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β)
    (hm : Phase (β*J/2) m) (h₀ : 0 < m)
    (hf : Tendsto (fun k => frob (P k) / Real.sqrt (n k)) atTop (𝓝 0)) (hp : ∀ k, 0 < n k) :
    let s := spin P hn hp hβ hj h₀
    let σ := Seed.oriented s
    Seed.Reference s σ ∧ Seed.Unsqueezed s σ ∧
    ∀ t : ℕ → ℝ, Tendsto t atTop atTop →
      Tendsto (fun i => t i/Real.sqrt (n i)) atTop (𝓝 0) →
      Seed.Squeezes s σ t ∧
      Tendsto (fun i => mean (Seed.measured s σ t i) (jx (n i))/n i) atTop (𝓝 m) ∧
      Tendsto (fun i => prepared (Seed.measured s σ t i)
        ((step (n i):ℂ) • trial (n i) ((J-Jz)⁻¹/(m*t i)))) atTop (𝓝 0) := by
  let s := spin P hn hp hβ hj h₀
  have ho : s.Order := spin_order hn hr hg hc hz hj hβ hm h₀ hf hp
  have w := Seed.reference ho
  exact ⟨w,reference_squeezing hn hr hg hc hz hj hβ hm h₀ hf hp _ w.toTwirl
    ((w.center_iff ho).mp w.center) w.transverse⟩


end Squeezing.GraphEnergy.Gaussian
