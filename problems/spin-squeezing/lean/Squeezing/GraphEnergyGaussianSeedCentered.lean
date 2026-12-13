module

public import Squeezing.GraphEnergyGaussianSeedCovariance

@[expose] public section

/-!
# The exact cost and the converse at a prescribed time

When the measured y and z means vanish, the entire transverse plane
is available to the spin witness. The determinant bound and a matching
trial direction then give the asymptotic optimum from thermal data.
-/

noncomputable section
namespace Squeezing.Velocity.Pointer.Seed
open ChainOperators GuardHilbert HybridGibbs GibbsSymmetry TowerIdentity Conjecture
  Ward Mixed RotationSpectrum.Radius
open scoped InnerProductSpace

open RotationSpectrum Filter MixedNoise
open scoped Topology

variable {β χ m : ℝ} {s : Spin.System β χ m} {σ : ∀ n, Op (s.f.sites n)} {t u : ℕ → ℝ}

structure Centered (s : Spin.System β χ m) (σ : ∀ n, Op (s.f.sites n)) : Prop
    extends Reference s σ where
  y : ∀ t n, mean (Seed.measured s σ t n) (jy (s.f.sites n)) = 0
  z : ∀ t n, mean (Seed.measured s σ t n) (jz (s.f.sites n)) = 0

def Centered.readout (w : Centered s σ) (hu : Window s.spacing u) (n : ℕ) : Readout where
  N := s.f.sites n
  pos := s.sites n
  state := Seed.measured s σ (duration s u) n
  density := (w.measured _).pos n
  normalized := (w.measured _).trace n
  y := w.y _ _
  z := w.z _ _
  s := slope s u n
  scale := div_pos s.suscept (mul_pos s.signal (duration_pos hu n))

theorem Centered.entries (w : Centered s σ) (h : s.Order) (hu : Window s.spacing u) :
    Entries (w.readout hu) (fun i => s.experiments.response i (u i)) (2*m) (4*χ/β) :=
  ⟨mul_pos (by norm_num) s.signal,div_pos (mul_pos (by norm_num) s.suscept) s.temp,
    w.magnetization h hu,(w.measured _).second_limit h,w.shear h hu,slope_small hu,w.response h hu⟩

theorem Centered.limit_cost (w : Centered s σ) (h : s.Order) (hu : Window s.spacing u)
    {a : ℝ} (ha : 0 < a)
    (hp : Tendsto (fun n => s.experiments.response n (u n)) atTop (𝓝 a)) :
    LimitCost (w.readout hu) (χ/(β*m^2)*(1-1/a)) := by
  have he := (w.entries h hu).limit_cost ha hp
  rw [show 4*χ/β/(2*m)^2 = χ/(β*m^2) by ring] at he
  exact he

theorem Centered.response_iff (w : Centered s σ) (h : s.Order) (hu : Window s.spacing u) :
    Seed.Squeezes s σ (duration s u) ↔
      Tendsto (fun n => s.experiments.response n (u n)) atTop (𝓝 1) := by
  refine ⟨fun hg => ?_,w.witness h hu⟩
  have hh := (w.entries h hu).necessary hg
  let b := fun n => (s.experiments.m n).frame
  rw [s.experiments.response_eq b hu] at hh ⊢
  exact ((s.experiments.ordered (s.static h) b).control.power_limit hu).mpr hh


end Squeezing.Velocity.Pointer.Seed
