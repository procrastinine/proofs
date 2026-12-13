module

public import Squeezing.GraphEnergyTorqueChernoffGraph

@[expose] public section

/-!
# Measured velocities of signed spin graphs

Taking the axial shift equal to the row sum removes the uniform axial
interaction. Neither a spectral gap nor an ordering inequality between
the two coupling strengths is required.
-/

noncomputable section
namespace Squeezing.GraphEnergy.TorqueChernoff
open ChainOperators GuardHilbert HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity Velocity.Pointer Ward GibbsSymmetry
  TowerIdentity QuarticThermal.Distance
open ProductEnergy (logZ logZ_eq)
open DiagonalPressure (deformed deformed_symm)
open scoped InnerProductSpace
open Finset

variable {N k l : ℕ} {H G D : Op N} {β x R K L J B M c q : ℝ}
open HybridCasimir SpinTraces OAT RotationSpectrum GraphDynamics
open GraphSpin.Sparse (Kernels centered)
open Constrained (graph)
variable {T U P : Mat N} {A : Single} {Jz C δ η θ : ℝ}


theorem spin_symmetric (N : ℕ) (ha : Axis A) :
    (halfSpin N A).toLinearMap.IsSymmetric := by
  rw [halfSpin,CollectiveTraces.sumLocal,Finset.smul_sum]
  exact site_symmetric (W:=site A) fun i =>
    ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (ha.site_star i)

theorem spin_expansion (N : ℕ) (ha : Axis A) :
    Expansion (halfSpin N A) 2 (1/2) (1/2*N) :=
  (Spin.pauli ha.pauli N).grow (by decide) le_rfl le_rfl

theorem axial_mgf (ht : DiffuseSpin.Bonds T K) (hu : DiffuseSpin.Bonds U L)
    (hn : 0 < N) (ha : Axis A) (hβ : 0 < β) (θ x : ℝ) :
    let H := (graph T (centered U θ)).H
    mgf H (Complex.I • comm H (halfSpin N A)) β x ≤
      Real.exp (localCost 2 β (K+L/2+|θ|/4)*(1/2)^2*N*x^2) :=
  local_bound (graph T (centered U θ)).hH (spin_symmetric N ha)
    (shifted_expansion ht hu hn θ) (spin_expansion N ha) (by exact_mod_cast hn) hβ x

theorem signed_mgf (a : Kernels T U J Jz δ C η) (hn : 0 < N) (hc : 0 ≤ C)
    (ha : Axis A) (hβ : 0 < β) (x : ℝ) :
    let H := (graph T U).H + ((Jz/(2*N):ℝ):ℂ) • (jz N)^2
    mgf H (Complex.I • comm H (halfSpin N A)) β x ≤
      Real.exp (localCost 2 β (C+C/2+|Jz|/4)*(1/2)^2*N*x^2) := by
  rw [Constrained.axial_shift]
  exact axial_mgf (signed_bonds a hn hc).1 (signed_bonds a hn hc).2 hn ha hβ Jz x

theorem xxz_mgf (h : Regular P 0) (hn : 0 < N) (ha : Axis A)
    (hβ : 0 < β) (J Jz θ x : ℝ) :
    let H := xxz 0 J Jz P + ((θ/(2*N):ℝ):ℂ) • (jz N)^2
    mgf H (Complex.I • comm H (halfSpin N A)) β x ≤
      Real.exp (localCost 2 β (|J|+|Jz|/2+|θ|/4)*(1/2)^2*N*x^2) := by
  have he : xxz 0 J Jz P = (graph (J • P) (Jz • P)).H := rfl
  rw [he,Constrained.axial_shift]
  exact axial_mgf (DiffuseSpin.regular_bonds h J) (DiffuseSpin.regular_bonds h Jz)
    hn ha hβ θ x


end Squeezing.GraphEnergy.TorqueChernoff
