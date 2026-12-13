module

public import Squeezing.GraphEnergyConstrainedGibbs
public import Squeezing.DiffusePoincare

@[expose] public section

/-!
# The variational principle at fixed charge weights
-/

noncomputable section
namespace Squeezing.GraphEnergy.Constrained
open ChainOperators GuardHilbert HybridCasimir HybridGibbs Conjecture Thermal MeanField
  Mixed MixedNoise Velocity.Pointer SpinTraces OAT RotationSpectrum
open scoped InnerProductSpace

open ChargeLimit (avg)
open Finset

variable {N : ℕ} {w : Magnet N} {H σ : Op N} {β p : ℝ}


variable (f : w.Frame) (hq : w.Q = jz N)
include hq

/-- Equality in the fixed-weight variational principle is attained
by the charge-dependent Gibbs state. -/
theorem identity (β : ℝ) :
    pressure f β = (density f β).entropy - β*mean (ensemble f β) w.H := by
  let _ := f.inhabited
  have hh := Thermal.gibbs_entropy (score_symmetric f β) (score_level f hq β) (-1)
  rw [←base_mean (score_symmetric f β),normalized f hq β,Real.log_one,add_zero] at hh
  change (density f β).entropy = -1*mean (ensemble f β) (score f β) at hh
  rw [score,mean_add,mean_scale,charge f hq β] at hh
  rw [pressure]
  linarith only [hh]

theorem variational (β : ℝ) (d : Density σ) (hs : FixedCharge σ) :
    d.entropy - β*mean σ w.H ≤ pressure f β := by
  let _ := f.inhabited
  have hh := d.variational (score_level f hq β) (-1)
  rw [normalized f hq β,Real.log_one,score,mean_add,mean_scale,hs] at hh
  rw [pressure]
  linarith only [hh]

/-- A polarized product already has the specified charge histogram.
Its coherences between different charges need not be removed first. -/
theorem product_lower (β : ℝ) (hp : |p| < 1) :
    N*spinEntropy |p| - β*mean (Mixed.state N p 0) w.H ≤ pressure f β := by
  obtain ⟨d,hd⟩ := product_entropy_at N hp
  rw [←hd]
  exact variational f hq β d (product_charge _ _)

theorem pure_lower (β : ℝ) :
    -β*expval w.H (plusX N) ≤ pressure f β := by
  have d := DiffuseSpin.product_density N zero_le_one (le_refl 1)
  have hh := variational f hq β d (product_charge _ _)
  have he : mean (Mixed.state N 1 0) w.H = expval w.H (plusX N) := by
    rw [←GraphCost.initial,mean,projector_trace]
    rfl
  rw [he] at hh
  linarith only [hh,d.entropy_nonneg]

theorem entropy_floor (hp : |p| < 1)
    (he : mean (ensemble f β) w.H = mean (Mixed.state N p 0) w.H) :
    N*spinEntropy |p| ≤ (density f β).entropy := by
  have hh := product_lower f hq β hp
  rw [identity f hq,he] at hh
  linarith only [hh]

omit hq in
theorem log_bound (d : Density σ) (hh : H.toLinearMap.IsSymmetric) (β : ℝ) :
    d.entropy ≤ β*mean σ H + ProductEnergy.logZ H β := by
  obtain ⟨b,E,he⟩ := eigenbasis H hh
  let : NeZero (2^N) := ⟨by positivity⟩
  rw [ProductEnergy.logZ_eq he]
  exact d.variational he β

/-- Any charge-dependent addition to the Hamiltonian is a constant
in the fixed-weight variational problem. -/
theorem upper (β : ℝ) (g : ℝ → ℝ) :
    pressure f β ≤ ProductEnergy.logZ (w.H + Axial.profile N g) β + β*avg N g := by
  have hs : (w.H + Axial.profile N g).toLinearMap.IsSymmetric :=
    w.hH.add (Axial.profile_symmetric N g)
  have hv := log_bound (H:=w.H + Axial.profile N g) (density f β) hs β
  rw [mean_add,charge f hq β] at hv
  rw [identity f hq]
  linarith only [hv]

theorem upper_square (β c : ℝ) :
    pressure f β ≤ ProductEnergy.logZ (w.H + (c:ℂ) • (jz N)^2) β + β*(c*(N/4)) := by
  have hh := upper f hq β (fun y => c*y^2)
  rw [Axial.profile_quadratic,ChargeLimit.avg_mul,
    show avg N (fun y => y^2) = (N:ℝ)/4 from BinomialMoment.second N] at hh
  exact hh

theorem upper_axial (β Jz : ℝ) (hn : 0 < N) :
    pressure f β ≤ ProductEnergy.logZ (w.H + ((Jz/(2*N):ℝ):ℂ) • (jz N)^2) β +
      β*Jz/8 := by
  have hN : (0:ℝ)<N := by exact_mod_cast hn
  exact (upper_square f hq β (Jz/(2*N))).trans_eq (by field_simp; ring)

end Squeezing.GraphEnergy.Constrained
