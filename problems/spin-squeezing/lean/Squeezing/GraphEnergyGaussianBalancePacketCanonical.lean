module

public import Squeezing.GraphEnergyGaussianBalancePacketWeights
public import Squeezing.GraphEnergyGaussianBalancePacketLimits

@[expose] public section

/-!
# Gaussian packet approximation of the physical canonical state

The common auxiliary register has exactly the Gibbs marginal.
The comparison is simultaneous over the time window and over all
observables, including measurements that mix different spin lengths
and charges. The same conclusion holds with a quadratic charge weight.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Gaussian.Balance
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField Sharp
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT
open scoped InnerProductSpace


open RotationSpectrum TowerIdentity Ward GraphDynamics Filter
open scoped Topology

open Finset
namespace Packet
variable {N : ℕ} {w : Magnet N}


def Ladders.reference (s : Ladders N) (w : Magnet N) (β a t : ℝ) :=
  product (chirp N a t) (β*a)
    (∑ j ∈ range (N+1), s.block (base w.H β) j)

theorem Ladders.actual_deviation (s : Ladders N) (hq : w.Q = jz N)
    (β a t : ℝ) (K : ℕ → ℕ → Op N) :
    ‖read K (s.chart (s.output w β t)) - read K (s.reference w β a t)‖ =
      deviation K (chirp N a t) (β*a) (s.block (amplitude w β a t)) := by
  rw [s.output_chart hq β a,deviation,s.chart_density (amplitude_law w.frame β a t) hq]
  rfl

theorem Ladders.weighted_deviation (s : Ladders N) (hq : w.Q = jz N)
    (β a t : ℝ) (K : ℕ → ℕ → Op N) :
    ‖read K (sandwich (weight N) (s.chart (s.output w β t))) -
      read K (sandwich (weight N) (s.reference w β a t))‖ =
      deviation K (weightedChirp N a t) (β*a) (s.block (amplitude w β a t)) := by
  rw [s.output_chart hq β a,Ladders.reference,sandwich_sample,sandwich_product,
    deviation,s.chart_density (amplitude_law w.frame β a t) hq]
  rfl

theorem Ladders.physical_deviation (s : Ladders N) (hq : w.Q = jz N)
    (β a t : ℝ) (A : Op N) :
    ‖basisTrace (A*s.output w β t) - read (s.chart A) (s.reference w β a t)‖ =
      deviation (sandwich (fun i => star (discount N i)) (s.chart A))
        (weightedChirp N a t) (β*a) (s.block (amplitude w β a t)) := by
  rw [←s.chart_read,s.actual_deviation hq β a,discount_deviation]

open Finset
variable {n : ℕ → ℕ} {P : ∀ k, Mat (n k)} {J Jz β c u m θ D K : ℝ}
  {b U M Θ L R A : ℕ → ℝ}
variable {t e X Y : ℕ → ℝ} {C : ℝ}

theorem canonical_window (hn : Tendsto n atTop atTop)
    (hr : ∀ᶠ i in atTop, Regular (P i) 0) (hg : ∀ᶠ i in atTop, Gap (P i) c)
    (hc : 0 < c) (hz : 0 ≤ Jz) (hj : Jz < J) (hβ : 0 < β)
    (hb : Tendsto b atTop (𝓝 β)) (hu : 4 < β*J)
    (h : Tendsto (fun i => rate (P i)^2 / (n i:ℝ)) atTop (𝓝 0))
    (hw : Tendsto (fun i => t i^2*rate (P i)^2 / (n i:ℝ)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ (s : Ladders (n i)) (u : ℝ), |u| ≤ |t i| →
      let w := system J Jz (P i)
      let σ := s.output w (b i) u
      let τ := s.reference w (b i) (J-Jz) u
      (∀ K, Contracts K → ‖read K (sandwich (weight (n i)) (s.chart σ)) -
        read K (sandwich (weight (n i)) τ)‖ < ε) ∧
      (∀ K, Contracts K → ‖read K (s.chart σ) - read K τ‖ < ε) ∧
      ∀ A : Op (n i), ‖A‖ ≤ 1 → ‖basisTrace (A*σ) - read (s.chart A) τ‖ < ε := by
  filter_upwards [graph_window hn hr hg hc hz hj hβ hb hu h hw hε] with i hi
  intro s u ht
  dsimp only
  have hh (K : ℕ → ℕ → Op (n i)) (hk : Contracts K) :=
    hi s u _ K ht (chirp_weight (n i) (J-Jz) u) hk
  refine ⟨fun K hk => ?_,fun K hk => ?_,fun A hA => ?_⟩
  · rw [s.weighted_deviation rfl]
    exact hh K hk
  · rw [s.actual_deviation rfl,discount_deviation]
    exact hh _ (discount_contracts hk)
  rw [s.physical_deviation rfl]
  exact hh _ (discount_contracts (s.chart_contracts hA))

end Packet


end Squeezing.GraphEnergy.Gaussian.Balance
