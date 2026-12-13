module

public import Squeezing.GraphEnergyGaussianBalancePacketChart

@[expose] public section

/-!
# Restoring the quadratic phase

The comparison with the Gaussian uses the amplitude evolved with
the regular part of the energy. Restoring its scalar phase yields the
exact matrix of the physically evolved canonical state.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian.Balance
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

open GibbsSymmetry RotationSpectrum.Radius
open Finset
open GraphSpin (P P_commute P_idem P_hermitian P_mul casimir_P spin)
namespace Packet

variable {N j k l : ℕ}

variable {T A X Y B : Op N} {w : Magnet N} {β a z : ℝ}

open ChargeWave (phase_add norm_phase phase_lipschitz)
variable {f : w.Frame} {t : ℝ}


def fullAmplitude (w : Magnet N) (β t : ℝ) := propagator w.H t * gibbsRoot w.H β

def chirp (N : ℕ) (a t : ℝ) (j : ℕ) :=
  ChargeWave.phase (-t*(a/2*coordinate N j^2))

def weightedChirp (N : ℕ) (a t : ℝ) (j : ℕ) :=
  (Real.sqrt (normWeight N j):ℂ)*chirp N a t j

theorem chirp_unit (N : ℕ) (a t : ℝ) (j : ℕ) : ‖chirp N a t j‖ = 1 :=
  norm_phase _

theorem chirp_weight (N : ℕ) (a t : ℝ) : Weight N (weightedChirp N a t) := by
  intro j
  rw [weightedChirp,norm_mul,chirp_unit,mul_one,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,Real.sq_sqrt (normWeight_pos N j).le]

theorem full_diagonal (f : w.Frame) (β t : ℝ) (i : f.ι) :
    fullAmplitude w β t (f.B i) =
      ((Real.sqrt (f.prob β i):ℂ)*ChargeWave.phase (-t*f.E i)) • f.B i := by
  rw [fullAmplitude,mul_apply_eq_comp,root_diagonal f,map_smul,f.propagate,smul_smul]

theorem full_law (f : w.Frame) (β t : ℝ) : Law f β (fullAmplitude w β t) := by
  intro i
  refine ⟨_,full_diagonal f β t i,?_⟩
  rw [norm_mul,norm_phase,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    Real.sq_sqrt (f.prob_pos _ _).le]

theorem full_charge (hq : w.Q = jz N) (β a t : ℝ) (j : ℕ) :
    C N j*fullAmplitude w β t = chirp N a t j • (C N j*amplitude w β a t) := by
  let f := w.frame
  apply Velocity.on_basis f.B
  intro i
  rw [C_slice f hq,mul_apply_eq_comp,full_diagonal f,map_smul,smul_apply,
    mul_apply_eq_comp,amplitude_diagonal f,map_smul,slice_level]
  split
  · next h =>
      rw [smul_smul,chirp,mul_left_comm,←phase_add]
      have he : -t*(a/2*coordinate N j^2) + -t*free f a i = -t*f.E i := by
        rw [coordinate,mul_pow,step_sq,free,h]
        ring
      rw [he]
  simp

namespace Ladders

variable (s : Ladders N)

def canonical (w : Magnet N) (β : ℝ) := s.preparedState (gibbsRoot w.H β)

def output (w : Magnet N) (β t : ℝ) := evolve (propagator w.H t) (s.canonical w β)

theorem canonical_eq (w : Magnet N) (β : ℝ) :
    s.canonical w β = gibbsRoot w.H β*s.effect*gibbsRoot w.H β := by
  simp only [canonical,preparedState,effect,star_mul,root_star w.hH,mul_assoc]

theorem output_eq (w : Magnet N) (β t : ℝ) :
    s.output w β t = s.preparedState (fullAmplitude w β t) := by
  simp only [output,canonical,evolve,preparedState,fullAmplitude,star_mul,mul_assoc]

theorem output_twirl (hq : w.Q = jz N) (β t : ℝ) :
    0 ≤ s.output w β t ∧ basisTrace (s.output w β t) = 1 ∧
      twirl (s.output w β t) = base w.H β ∧
      ∀ A : Op N, Commute (jz N) A → mean (s.output w β t) A = gibbs w.H A β := by
  have h := full_law w.frame β t
  rw [s.output_eq]
  exact ⟨s.output_positive _,s.thermal_trace h hq,s.thermal_twirl h hq,
    fun _ hc => s.thermal_mean h hq hc⟩

theorem full_block (hq : w.Q = jz N) (β a t : ℝ) (j : ℕ) :
    s.block (fullAmplitude w β t) j = chirp N a t j • s.block (amplitude w β a t) j := by
  have he := full_charge hq β a t j
  rw [block,block]
  conv_lhs => rw [←s.target_star j,mul_assoc (star _),he,GibbsSymmetry.mul_scalar,
    ←mul_assoc (star _),s.target_star,GibbsSymmetry.scalar_mul]

theorem output_chart (hq : w.Q = jz N) (β a t : ℝ) :
    s.chart (s.output w β t) =
      sample (chirp N a t) (s.block (amplitude w β a t)) := by
  have hc := (full_law w.frame β t).commutes
  rw [hq] at hc
  funext i j
  rw [s.output_eq,s.chart_gram hc,s.full_block hq β a,s.full_block hq β a]
  rfl

end Ladders

end Packet


end Squeezing.GraphEnergy.Gaussian.Balance
