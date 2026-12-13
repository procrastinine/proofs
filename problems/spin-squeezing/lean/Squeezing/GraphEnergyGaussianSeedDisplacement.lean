module

public import Squeezing.GraphEnergyGaussianSeedReweight

@[expose] public section

/-!
# The physical displacement test at varying temperature

Thermal displacement is measured at the physical time. Passing to the
fixed-temperature system changes its normalized response by the square
of the clock ratio, which tends to one.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

variable {β χ m : ℝ} {s : Spin.System β χ m} {b t u : ℕ → ℝ}

def ThermalDisplacement (s : Spin.System β χ m) (b : ℕ → ℝ) : Prop :=
  ∀ t : ℕ → ℝ, (∀ᶠ i in atTop, 0 < t i) →
    Tendsto (fun i => t i/Real.sqrt (s.f.sites i)) atTop (𝓝 0) →
    Tendsto (fun i => (s.f.sites i:ℝ)*(s.experiments.m i).travel (b i) (t i)/t i^2)
      atTop (𝓝 (1/(β*χ)))

theorem scaled_response (s : Spin.System β χ m) (b : ℕ → ℝ)
    (hu : Window (reweight s b).spacing u) (i : ℕ) (hi : 0 < b i) :
    let T := (b i/β)*duration (reweight s b) u i
    (reweight s b).experiments.response i (u i) =
      β*χ*(b i/β)^2 * ((s.f.sites i:ℝ)*(s.experiments.m i).travel (b i) T/T^2) := by
  have hβ := s.temp
  have hχ := s.suscept
  have hi' := hu.pos i
  have hd := Real.sqrt_pos.mpr (s.volume i)
  change (β/χ)*((reweight s b).experiments.m i).travel β
      (duration (reweight s b) u i) / u i^2 = _
  rw [reweight_travel,duration_eq]
  change (β/χ)*(s.experiments.m i).travel (b i)
      (b i/β*(χ*u i*Real.sqrt (s.f.sites i))) / u i^2 =
    β*χ*(b i/β)^2 * ((s.f.sites i:ℝ)*(s.experiments.m i).travel (b i)
      (b i/β*(χ*u i*Real.sqrt (s.f.sites i))) / (b i/β*(χ*u i*Real.sqrt (s.f.sites i)))^2)
  field_simp
  rw [Real.sq_sqrt (s.volume i).le]
  ring

theorem reweight_response (hb : Tendsto b atTop (𝓝 β)) (hv : ThermalDisplacement s b)
    (hu : Window (reweight s b).spacing u) :
    Tendsto (fun i => (reweight s b).experiments.response i (u i)) atTop (𝓝 1) := by
  let T := fun i => (b i/β)*duration (reweight s b) u i
  have hβ := s.temp
  have hχ := s.suscept
  have hr := ratio_one hβ hb
  have hp : ∀ᶠ i in atTop, 0 < T i :=
    (hb.eventually_const_lt hβ).mono fun i hi =>
      mul_pos (div_pos hi hβ) (duration_pos hu _)
  have he : Tendsto (fun i => T i / Real.sqrt (s.f.sites i)) atTop (𝓝 0) := by
    have ht := hr.mul (duration_early hu)
    rw [mul_zero] at ht
    exact ht.congr fun i => (mul_div_assoc _ _ _).symm
  have ht := ((hr.pow 2).const_mul (β*χ)).mul (hv T hp he)
  rw [one_pow,mul_one,mul_one_div,div_self (mul_pos hβ hχ).ne'] at ht
  exact ht.congr' ((hb.eventually_const_lt hβ).mono fun i hi =>
    (scaled_response s b hu i hi).symm)


end Squeezing.GraphEnergy.Gaussian
