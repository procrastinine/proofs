module

public import Squeezing.GraphEnergyGaussianSeedTrialClock

@[expose] public section

/-!
# Measured output for a converging temperature sequence

Both the measurement on the sample and the measurement on a purifying
copy admit a single preparation before the clock is chosen. For every
diverging time below √N, the original Hamiltonian gives a vanishing
Wineland witness with macroscopic signal. The explicit regression slope
uses only the limiting magnetization and susceptibility.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

variable {β χ m : ℝ} {s : Spin.System β χ m} {b t u : ℕ → ℝ}


def Readout (s : Spin.System β χ m) (σ : ∀ i, Op (s.f.sites i)) (t : ℕ → ℝ) : Prop :=
  Seed.Squeezes s σ t ∧
  Tendsto (fun i => mean (Seed.measured s σ t i) (jx (s.f.sites i))/s.f.sites i)
    atTop (𝓝 m) ∧
  Tendsto (fun i => prepared (Seed.measured s σ t i)
    ((s.spacing.step i:ℂ) • trial (s.f.sites i) (χ/(m*t i)))) atTop (𝓝 0)

def FullWindow (s : Spin.System β χ m) (σ : ∀ i, Op (s.f.sites i)) : Prop :=
  Seed.Unsqueezed s σ ∧ ∀ t : ℕ → ℝ, Seed.Early s t → Readout s σ t

variable {σ : ∀ i, Op (s.f.sites i)}

theorem at_rescaled_time (hb : Tendsto b atTop (𝓝 β)) (t : ℕ → ℝ) :
    ∀ᶠ i in atTop, Seed.measured (reweight s b) σ (fun i => t i/(b i/β)) i =
      Seed.measured s σ t i := by
  filter_upwards [hb.eventually_const_lt s.temp] with i hi
  change evolve (propagator (rescale (s.f.H i) (b i/β)) (t i/(b i/β))) (σ i) = _
  rw [rescale_propagator,mul_div_cancel₀ _ (div_pos hi s.temp).ne']
  rfl

theorem transport (hb : Tendsto b atTop (𝓝 β)) (hσ : ∀ i, 0 ≤ σ i)
    (hz : ∃ C, ∀ᶠ i in atTop, prepared (σ i) (jz (s.f.sites i)) ≤ C*Real.sqrt (s.f.sites i))
    (ht : Readout (reweight s b) σ (fun i => t i/(b i/β))) :
    Readout s σ t := by
  obtain ⟨⟨q,hq,hw⟩,hx,hy⟩ := ht
  have he := at_rescaled_time (s:=s) (σ:=σ) hb t
  refine ⟨⟨q,hq,?_⟩,hx.congr' ?_,clock_regression (s:=s) hb
    (fun i => after_positive (hσ i) _) ?_ (hy.congr' ?_)⟩
  · filter_upwards [he,hw] with i hi hh
    exact hi ▸ hh
  · filter_upwards [he] with i hi
    exact congrArg (fun A => mean A (jx (s.f.sites i))/s.f.sites i) hi
  · obtain ⟨C,hC⟩ := hz
    refine ⟨C,hC.mono fun i hi => ?_⟩
    rw [Seed.measured,after_rms (s.f.hermitian i),
      Velocity.translate_unchanged (s.f.hermitian i) (s.axial i)]
    exact hi
  filter_upwards [he] with i hi
  exact congrArg (fun A => prepared A ((s.spacing.step i:ℂ) •
    trial (s.f.sites i) (χ/(m*(t i/(b i/β)))))) hi

theorem reference_transport (hb : Tendsto b atTop (𝓝 β))
    (h : (reweight s b).Order) (hv : ThermalDisplacement s b)
    (w : Seed.Reference (reweight s b) σ) : FullWindow s σ := by
  refine ⟨w.unsqueezed h,fun t ht => ?_⟩
  have he := reweight_early s hb ht
  refine transport hb w.pos ?_ (w.physical h (fun _ => reweight_response hb hv) he.1 he.2)
  refine ⟨Real.sqrt (χ/β)+1,?_⟩
  filter_upwards [(w.axial_rms h).eventually_lt_const (lt_add_one _)] with i hi
  exact ((div_lt_iff₀ (Real.sqrt_pos.mpr (s.volume i))).mp hi).le

theorem direct_transport (hb : Tendsto b atTop (𝓝 β))
    (h : (reweight s b).Order) (hv : ThermalDisplacement s b) :
    FullWindow s (oriented (reweight s b)) := by
  refine ⟨initial_bounds h,fun t ht => ?_⟩
  have he := reweight_early s hb ht
  have hh := measured_window _ h (fun _ => reweight_response hb hv) he.1 he.2
  exact transport hb (oriented_positive _) ⟨_,initial_charge h⟩ ⟨hh.1,contrast h he.2,hh.2⟩


end Squeezing.GraphEnergy.Gaussian
