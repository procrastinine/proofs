module

public import Squeezing.GraphEnergyClippedTransport
public import Squeezing.RadiusGrowth
public import Squeezing.GraphEnergyGaussianTails
public import Squeezing.GraphEnergyThermalEnergy

@[expose] public section

/-!
# Energy and axial structure factor throughout the physical quench

The exchange Hamiltonian is unchanged throughout the evolution. Any
additional unitary that commutes with energy and charge may also be
included. The bound depends on the lattice through an inverse trace.
-/

noncomputable section
namespace Squeezing.GraphEnergy.Clipped
open Finset
open scoped ComplexConjugate

variable {Γ : Type} [Fintype Γ] [AddCommGroup Γ]
open scoped Classical
variable {A : Mode Γ → ℝ} {E g μ : ℝ}
open ChainOperators SpinTraces OAT HybridCasimir GuardHilbert Exchange
  CollectiveTraces Conjecture
open GraphSpin.Sparse (axial)
open scoped InnerProductSpace

variable {N : ℕ} {v : Space N} {i j : Fin N}

namespace Walk
variable (p : Walk Γ)


open Mixed

theorem unitary_transport (q : Fin N ≃ Γ) {U : Op N}
    (hv : ‖v‖ = 1) (hs : Exchange.Symmetric v) (hg : 0 < g)
    (hu : U ∈ unitary (Op N)) (hq : Commute U (jz N))
    (hh : Commute U (Radius.H (p.matrix q) (1-g))) :
    Radius.singletCost (p.matrix q) (U v) ≤ 410*g^2*p.trace g ∧
      ∑ k, |structureFactor q (U v) k - structureFactor q v k| ≤ 425*g*p.trace g := by
  apply p.transport q hv hs ((ContinuousLinearMap.norm_map_of_mem_unitary hu v).trans hv) hg
  · rw [←mul_apply_eq_comp,←hq.eq,mul_apply_eq_comp]
    exact ContinuousLinearMap.norm_map_of_mem_unitary hu _
  have he := (Unitary.mem_iff.mp hu).1
  rw [expval,expval,←mul_apply_eq_comp,←hh.eq,mul_apply_eq_comp,
    ←ContinuousLinearMap.adjoint_inner_right,←ContinuousLinearMap.star_eq_adjoint,
    ←mul_apply_eq_comp,he,one_apply_eq_self]

/-- Every symmetric input, including the individual symmetric charge sectors. -/
theorem symmetric_quench (q : Fin N ≃ Γ) (hv : ‖v‖ = 1) (hs : Exchange.Symmetric v)
    (hg : 0 < g) (t : ℝ) :
    let u := Radius.flow (p.matrix q) (1-g) t v
    Radius.singletCost (p.matrix q) u ≤ 410*g^2*p.trace g ∧
      ∑ k, |structureFactor q u k - structureFactor q v k| ≤ 425*g*p.trace g :=
  p.unitary_transport q hv hs hg (propagator_unitary (Radius.H_symm _ _) t)
    (propagator_commutes (Gaussian.conserved _ _ _) _) (propagator_commutes (Commute.refl _) _)

include p in
theorem polarized_spectrum (q : Fin N ≃ Γ) (k : Mode Γ) :
    structureFactor q (plusX N) k = 1/4 := by
  have hz : structureFactor q (plusX N) 0 = 1/4 := by
    rw [zero_mode,←ChargeTorque.z_square,Thermal.axial_plus,←volume_eq q]
    have h := vol_pos Γ
    field_simp
  by_cases hk : k = 0
  · exact hk.symm ▸ hz
  have hs := plusX_symmetric N
  have hv := plusX_norm N
  rw [p.symmetric_flat q hv hs k hk]
  have hh := p.symmetric_mass q hv hs
  rw [hz] at hh
  apply mul_left_cancel₀ (show volume Γ-1 ≠ 0 by linarith only [p.two_le])
  linarith only [hh]

/-- All real times and every strictly easy-plane shift. -/
theorem polarized (q : Fin N ≃ Γ) (hg : 0 < g) (t : ℝ) :
    let u := Radius.flow (p.matrix q) (1-g) t (plusX N)
    Radius.singletCost (p.matrix q) u ≤ 410*g^2*p.trace g ∧
      ∑ k, |structureFactor q u k - 1/4| ≤ 425*g*p.trace g := by
  simpa only [p.polarized_spectrum q] using
    p.symmetric_quench q (plusX_norm N) (plusX_symmetric N) hg t

end Walk


end Squeezing.GraphEnergy.Clipped
