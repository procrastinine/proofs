module

public import Squeezing.FieldRelease
public import Squeezing.GraphEnergyThermalGibbs
public import Squeezing.ProductEnergyGibbs
public import Squeezing.ProductEnergyTrajectory
public import Squeezing.WardWeight

@[expose] public section

/-!
# Thermal and ground-state preparations

A deficit of free energy above the Gibbs minimum bounds how much
energy can be extracted by any unitary. At zero temperature the
same argument uses the energy above the ground state.
-/

noncomputable section
namespace Squeezing.FieldRelease

open ChainOperators Conjecture Mixed MixedNoise GuardHilbert TowerIdentity Ward
  Velocity GraphEnergy GraphEnergy.Thermal
open Filter
open scoped Topology InnerProductSpace

variable {N : ℕ} {H X A B σ U : Op N} {h C δ β : ℝ}


open HybridGibbs Velocity.Pointer
variable {E : ℝ} {v : Space N}

theorem orbit_density (d : Density σ) (hu : U ∈ unitary (Op N)) :
    Density (evolve U σ) := by
  constructor
  · rw [ContinuousLinearMap.nonneg_iff_isPositive]
    exact (ContinuousLinearMap.nonneg_iff_isPositive.mp d.positive).conj_adjoint U
  rw [evolve,GibbsSymmetry.cyclic,←mul_assoc,(Unitary.mem_iff.mp hu).1,one_mul,d.trace]

theorem orbit_entropy (d : Density σ) (hu : U ∈ unitary (Op N)) :
    (orbit_density d hu).entropy = d.entropy := by
  let b := d.basis.map (Unitary.linearIsometryEquiv ⟨U,hu⟩)
  have he (i) : evolve U σ (b i) = (d.p i:ℂ) • b i :=
    ProductEnergy.evolve_level hu (d.eigen i)
  exact ((orbit_density d hu).entropy_in he).trans (d.entropy_in d.eigen).symm

theorem free_energy (hs : H.toLinearMap.IsSymmetric) (d : Density σ) (β : ℝ) :
    d.entropy ≤ β*mean σ H + ProductEnergy.logZ H β := by
  obtain ⟨_,_,he⟩ := eigenbasis _ hs
  let : NeZero (2^N) := ⟨by positivity⟩
  rw [ProductEnergy.logZ_eq he]
  exact d.variational he β

theorem thermal (hs : H.toLinearMap.IsSymmetric) (d : Density σ) (hβ : 0 < β)
    (hw : β*mean σ H + ProductEnergy.logZ H β - d.entropy ≤ β*δ) :
    Passive H σ δ := by
  refine ⟨d,nonneg_of_mul_nonneg_right
    (le_trans (sub_nonneg.mpr (free_energy hs d β)) hw) hβ,?_⟩
  intro U hu
  have hh := free_energy hs (orbit_density d hu) β
  rw [orbit_entropy d hu] at hh
  apply le_of_mul_le_mul_left _ hβ
  linear_combination hw + hh

theorem gibbs_state (hs : H.toLinearMap.IsSymmetric) (hβ : 0 ≤ β) :
    Passive H (base H β) := by
  rcases hβ.eq_or_lt with h|h
  · subst β
    refine ⟨gibbs_density hs 0,le_rfl,?_⟩
    intro U hu
    have hh : Commute U (base H 0) := by
      have hz : (0:ℂ) • H = 0 := by ext v; simp
      rw [base,root_sq hs,Complex.ofReal_zero,neg_zero,hz,NormedSpace.exp_zero]
      exact (HybridQuench.commute_scalar (Commute.one_left _) _).symm
    rw [ProductEnergy.conserved hu hh,add_zero]
  apply thermal hs (gibbs_density hs β) h
  obtain ⟨_,_,he⟩ := eigenbasis _ hs
  let : NeZero (2^N) := ⟨by positivity⟩
  rw [ProductEnergy.logZ_eq he,gibbs_entropy hs he,base_mean hs,sub_self,mul_zero]

theorem pure_density (hv : ‖v‖=1) : Density (Mixed.projector v) := by
  constructor
  · rw [ContinuousLinearMap.nonneg_iff_isPositive]
    exact InnerProductSpace.isPositive_rankOne_self _
  rw [←mul_one (Mixed.projector _),projector_trace,one_apply_eq_self,
    inner_self_eq_norm_sq_to_K,hv]
  norm_num

theorem pure_mean (v : Space N) (A : Op N) :
    mean (Mixed.projector v) A = expval A v := by
  rw [mean,projector_trace]
  rfl

theorem energy_lower (d : Density σ) (hg : ∀ v : Space N, E*‖v‖^2 ≤ expval H v) :
    E ≤ mean σ H := by
  rw [d.diagonal]
  have hu := Finset.sum_le_sum (s:=Finset.univ) fun i _ =>
    mul_le_mul_of_nonneg_left (hg (d.basis i)) (d.p_nonneg i)
  simpa only [d.basis.norm_eq_one,one_pow,mul_one,←Finset.sum_mul,d.sum_p,one_mul] using hu

theorem approximate_ground (d : Density σ) (hg : ∀ v : Space N, E*‖v‖^2 ≤ expval H v)
    (hw : mean σ H ≤ E+δ) : Passive H σ δ := by
  refine ⟨d,by linarith only [hw,energy_lower d hg],?_⟩
  exact fun _ hu => hw.trans (add_le_add_left (energy_lower (orbit_density d hu) hg) _)

theorem ground_state (hg : Ground H E v) : Passive H (Mixed.projector v) := by
  apply approximate_ground (pure_density hg.unit) hg.minimum
  rw [pure_mean,level_expval _ _ _ hg.unit hg.eigen,add_zero]

theorem gibbs_release (hs : H.toLinearMap.IsSymmetric) (hx : X.toLinearMap.IsSymmetric)
    (hh : 0 < h) (hc : ‖comm X (comm H X)‖ ≤ C) (hβ : 0 ≤ β) (t : ℝ) :
    0 ≤ loss H X (base (field H X h) β) t ∧
      loss H X (base (field H X h) β) t ≤ C*h*t^2/2 :=
  (gibbs_state (field_symmetric hs hx h) hβ).exact hs hx hh hc t

theorem ground_release (hs : H.toLinearMap.IsSymmetric) (hx : X.toLinearMap.IsSymmetric)
    (hh : 0 < h) (hc : ‖comm X (comm H X)‖ ≤ C)
    (hg : Ground (field H X h) E v) (t : ℝ) :
    0 ≤ expval X v - expval X (propagator H t v) ∧
      expval X v - expval X (propagator H t v) ≤ C*h*t^2/2 := by
  simpa only [loss,after,evolve_projector,pure_mean] using
    (ground_state hg).exact hs hx hh hc t

end Squeezing.FieldRelease
