module

public import Squeezing.GraphEnergyGaussianSeedReadout
public import Squeezing.GraphEnergyGaussianSeedVariance
public import Squeezing.GraphEnergyGaussianRotorMeasured

@[expose] public section

/-!
# Squeezing in physical time for phase references

The initial and final estimates concern a single spin state. The response
hypothesis can be tested in equilibrium and does not mention the choice
of reference.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer.Seed
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

open RotationSpectrum Filter MixedNoise
open scoped Topology

variable {β χ m : ℝ} {s : Spin.System β χ m} {σ : ∀ n, Op (s.f.sites n)} {t u : ℕ → ℝ}


theorem Reference.physical (w : Reference s σ) (h : s.Order)
    (hs : ∀ u, Window s.spacing u →
      Tendsto (fun i => s.experiments.response i (u i)) atTop (𝓝 1))
    (ht : Tendsto t atTop atTop)
    (he : Tendsto (fun i => t i / Real.sqrt (s.f.sites i)) atTop (𝓝 0)) :
    Seed.Squeezes s σ t ∧
    Tendsto (fun i => mean (Seed.measured s σ t i) (jx (s.f.sites i))/s.f.sites i)
      atTop (𝓝 m) ∧
    Tendsto (fun i => Ward.prepared (Seed.measured s σ t i)
      ((s.spacing.step i:ℂ) • trial (s.f.sites i) (χ/(m*t i)))) atTop (𝓝 0) := by
  obtain ⟨u,hu,hd⟩ := GraphEnergy.Gaussian.physical_window s ht he
  obtain ⟨q,hq,hw⟩ := w.witness h hu (hs u hu)
  refine ⟨⟨q,hq,?_⟩,w.contrast h he,(w.output_regression h hu (hs u hu)).congr' ?_⟩
  · filter_upwards [hd,hw] with i hi hh
    unfold Seed.measured at hh ⊢
    rwa [←hi]
  filter_upwards [hd] with i hi
  rw [Seed.measured,Seed.measured,Pointer.slope,hi]

theorem Reference.scalable (w : Reference s σ) (h : s.Order) (he : s.Two) :
    Unsqueezed s σ ∧ ∃ t : ℕ → ℝ, (∀ n, 0 < t n) ∧ Tendsto t atTop atTop ∧
      Tendsto (fun n => t n/Real.sqrt (s.f.sites n)) atTop (𝓝 0) ∧
      Tendsto (fun i => mean (Seed.measured s σ t i) (jx (s.f.sites i))/s.f.sites i)
        atTop (𝓝 m) ∧ Seed.Squeezes s σ t := by
  obtain ⟨u,hu,hp⟩ := (s.two_iff h).mp he
  exact ⟨w.unsqueezed h,duration s u,duration_pos hu,duration_long hu,duration_early hu,
    w.contrast h (duration_early hu),w.witness h hu hp⟩


end Squeezing.Velocity.Pointer.Seed
