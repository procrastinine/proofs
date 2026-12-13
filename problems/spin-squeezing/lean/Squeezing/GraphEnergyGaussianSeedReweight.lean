module

public import Squeezing.GraphEnergyGaussianSeedTemperature

@[expose] public section

/-!
# A fixed-temperature system representing a sequence of Gibbs ensembles

The size, measured spins and susceptibility parameter stay unchanged.
Thermal expectations for the new system are exactly those of the original
system at the prescribed inverse temperatures.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

variable {β χ m : ℝ} {s : Spin.System β χ m} {b t u : ℕ → ℝ}


def reweight (s : Spin.System β χ m) (b : ℕ → ℝ) : Spin.System β χ m where
  f := ⟨s.f.sites,s.f.growing,fun n => rescale (s.f.H n) (b n/β),
    fun n => rescale_symm (s.f.hermitian n) _⟩
  sites := s.sites
  axial n := rescale_commute (s.axial n) _
  temp := s.temp
  suscept := s.suscept
  signal := s.signal

theorem ratio_one (hβ : 0 < β) (hb : Tendsto b atTop (𝓝 β)) :
    Tendsto (fun n => b n/β) atTop (𝓝 1) := by
  simpa only [div_self hβ.ne'] using hb.div_const β

theorem reweight_gibbs (s : Spin.System β χ m) (b : ℕ → ℝ) (i : ℕ) (A : Op (s.f.sites i)) :
    gibbs ((reweight s b).f.H i) A β = gibbs (s.f.H i) A (b i) :=
  rescale_gibbs (s.f.hermitian i) s.temp _ _

theorem reweight_radial (s : Spin.System β χ m) (b : ℕ → ℝ) (i : ℕ) :
    ((reweight s b).transverse i).radial β = (s.transverse i).radial (b i) :=
  reweight_gibbs s b i _

theorem reweight_travel (s : Spin.System β χ m) (b : ℕ → ℝ) (i : ℕ) (t : ℝ) :
    ((reweight s b).experiments.m i).travel β t =
      (s.experiments.m i).travel (b i) ((b i/β)*t) := by
  let A : Op (s.f.sites i) := (s.experiments.m i).A
  let T (H : Op (s.f.sites i)) (x : ℝ) := star (propagator H x)*A*propagator H x - A
  have hh : T ((reweight s b).f.H i) t = T (s.f.H i) (b i/β*t) := by
    unfold T
    rw [show (reweight s b).f.H i = rescale (s.f.H i) (b i/β) from rfl,rescale_propagator]
  change gibbs ((reweight s b).f.H i)
    (star (T ((reweight s b).f.H i) t) * T ((reweight s b).f.H i) t) β = _
  rw [hh,reweight_gibbs]
  rfl

theorem reweight_order (h : s.Order) (hb : Tendsto b atTop (𝓝 β))
    (hr : Tendsto (fun i => (s.transverse i).radial (b i)) atTop (𝓝 0))
    (hq : Tendsto (fun i => gibbs (s.f.H i) (jz (s.f.sites i)^2) (b i) / s.f.sites i)
      atTop (𝓝 (χ/β))) :
    (reweight s b).Order := by
  obtain ⟨k,K,hK,hbnd⟩ := h.bounded
  refine ⟨⟨k,2*K,by positivity,?_⟩,hr.congr (fun i => (reweight_radial s b i).symm),?_⟩
  · have ht := (ratio_one s.temp hb).abs
    rw [abs_one] at ht
    filter_upwards [ht.eventually_lt_const one_lt_two,hbnd] with i hi he
    exact rescale_bound he hK hi.le
  have hh := hq.const_mul β
  rw [mul_div_cancel₀ _ s.temp.ne'] at hh
  refine hh.congr fun i => ?_
  rw [mul_div_assoc]
  exact congrArg (fun a : ℝ => β*(a/s.f.sites i))
    (reweight_gibbs s b i (jz (s.f.sites i)^2)).symm

theorem reweight_early (s : Spin.System β χ m) (hb : Tendsto b atTop (𝓝 β))
    (ht : Seed.Early s t) : Seed.Early (reweight s b) (fun n => t n/(b n/β)) := by
  have hh := ratio_one s.temp hb
  refine ⟨?_,?_⟩
  · have hi := hh.inv₀ one_ne_zero
    rw [inv_one] at hi
    exact (ht.1.atTop_mul_pos zero_lt_one hi).congr fun i => (div_eq_mul_inv _ _).symm
  have he := ht.2.div hh one_ne_zero
  rw [zero_div] at he
  exact he.congr fun i => div_right_comm _ _ _


end Squeezing.GraphEnergy.Gaussian
