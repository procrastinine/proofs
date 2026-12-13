module

public import Squeezing.GraphEnergyGaussianSeedCentered
public import Squeezing.GraphEnergyGaussianSeedWindow

@[expose] public section

/-!
# When an ordered phase reference squeezes

An early observation time diverges but remains small compared with
the square root of volume. The existence of a squeezing sequence of
such times is equivalent to two echo tests and to a single line in the
transition spectrum. Squeezing for every such sequence instead requires
the low-frequency moment test.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer.Seed
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

open RotationSpectrum Filter MixedNoise
open scoped Topology

variable {β χ m : ℝ} {s : Spin.System β χ m} {σ : ∀ n, Op (s.f.sites n)} {t u : ℕ → ℝ}

def Early (s : Spin.System β χ m) (t : ℕ → ℝ) : Prop :=
  Tendsto t atTop atTop ∧ Tendsto (fun n => t n/Real.sqrt (s.f.sites n)) atTop (𝓝 0)

def SomeTime (s : Spin.System β χ m) (σ : ∀ n, Op (s.f.sites n)) : Prop :=
  ∃ t : ℕ → ℝ, Early s t ∧ Seed.Squeezes s σ t

def EveryTime (s : Spin.System β χ m) (σ : ∀ n, Op (s.f.sites n)) : Prop :=
  ∀ t : ℕ → ℝ, Early s t → Seed.Squeezes s σ t

theorem Squeezes.congr {v : ℕ → ℝ} (h : Seed.Squeezes s σ t)
    (he : ∀ᶠ i in atTop, t i = v i) : Seed.Squeezes s σ v := by
  obtain ⟨q,hq,hw⟩ := h
  refine ⟨q,hq,?_⟩
  filter_upwards [hw,he] with i hi he'
  unfold Seed.measured at hi ⊢
  rwa [←he']

theorem Centered.two_iff (w : Centered s σ) (h : s.Order) :
    SomeTime s σ ↔ s.Two := by
  rw [s.two_iff h]
  constructor
  · rintro ⟨v,⟨ht,he⟩,hs⟩
    obtain ⟨u,hu,hd⟩ := GraphEnergy.Gaussian.physical_window s ht he
    exact ⟨u,hu,(w.response_iff h hu).mp (hs.congr (hd.mono fun _ ha => ha.symm))⟩
  rintro ⟨u,hu,hp⟩
  exact ⟨duration s u,⟨duration_long hu,duration_early hu⟩,w.witness h hu hp⟩

theorem Centered.line_iff (w : Centered s σ) (h : s.Order)
    (b : ∀ n, (s.experiments.m n).Frame) :
    SomeTime s σ ↔ Line (fun n => (s.experiments.spectrum b n).law) := by
  rw [w.two_iff h,←s.line_two h b]

theorem Centered.joint_iff (w : Centered s σ) (h : s.Order)
    (b : ∀ n, (s.experiments.m n).Frame) :
    SomeTime s σ ↔ Tendsto (fun n => (s.experiments.spectrum b n).law.joint)
      atTop (𝓝 (jointNormal (β/χ))) := by
  rw [w.two_iff h,s.two_joint h b]

theorem Centered.central_iff (w : Centered s σ) (h : s.Order)
    (b : ∀ n, (s.experiments.m n).Frame) :
    SomeTime s σ ↔ Central (fun n => (s.experiments.spectrum b n).law) 1 := by
  have hh := s.experiments.ordered (s.static h) b
  rw [w.line_iff h b,←hh.central_iff,hh.line_iff]

theorem Centered.all_iff (w : Centered s σ) (h : s.Order)
    (b : ∀ n, (s.experiments.m n).Frame) :
    EveryTime s σ ↔ Low s.spacing (fun n => (s.experiments.spectrum b n).law) 1 := by
  rw [←s.experiments.full_motion_iff (s.static h) b]
  constructor
  · intro he u hu
    exact (w.response_iff h hu).mp (he _ ⟨duration_long hu,duration_early hu⟩)
  exact fun he _ ht => (w.physical h he ht.1 ht.2).1


end Squeezing.Velocity.Pointer.Seed
