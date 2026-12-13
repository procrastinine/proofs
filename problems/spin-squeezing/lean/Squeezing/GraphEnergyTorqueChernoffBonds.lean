module

public import Squeezing.GraphEnergyTorqueChernoffLocal

@[expose] public section

/-!
# Two-site interactions and one-site probes

The operators on distinct bonds may differ and the graph may be weighted.
Both orientations can contribute, and a diagonal term is allowed.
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

variable {N k l : ℕ} {H G X D : Op N} {β x R K L J B M c q : ℝ}


theorem pair_expansion (U : Fin N → Fin N → Op N)
    (hu : ∀ i j, Supported {i,j} (U i j))
    (hk : 0 ≤ K) (hl : 0 ≤ L) (hr : ∀ i, ∑ j, ‖U i j‖ ≤ K)
    (hc : ∀ j, ∑ i, ‖U i j‖ ≤ L) :
    Expansion (∑ i, ∑ j, U i j) 2 (K+L) ((K+L)*N) := by
  let S : Fin N → Finset (Fin N) := fun i => {i}
  let W : Fin N → Op N := fun _ => 1
  have he : OnSite S (fun i => ‖W i‖) 1 := by intro i; simp [W,S]
  have ha := Expansion.pairs (X:=W) (Y:=W) U hk hl (by norm_num : (0:ℝ) ≤ 1)
    (by norm_num : (0:ℝ) ≤ 1) he he (by simp [W] : (∑ i, ‖W i‖) ≤ (N:ℝ))
    (fun _ => le_of_eq (card_singleton _)) (fun _ => le_of_eq (card_singleton _))
    (fun _ => singleton_nonempty _) (fun i j => by simpa [S] using hu i j)
    (fun i => by simpa [W] using hr i) (fun j => by simpa [W] using hc j)
  simp only [mul_one] at ha
  exact ha.grow le_rfl le_rfl
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hk) (Nat.cast_nonneg _))

theorem site_expansion (W : Fin N → Op N) (hw : ∀ i, Supported {i} (W i))
    (hj : 0 ≤ J) (hb : ∀ i, ‖W i‖ ≤ J) :
    Expansion (∑ i, W i) 2 J (J*N) := by
  refine Expansion.of_site W (fun i => {i}) hw (by simp) (fun _ => singleton_nonempty _) hj ?_
  intro i
  simpa using hb i

theorem site_symmetric {W : Fin N → Op N}
    (hw : ∀ i, (W i).toLinearMap.IsSymmetric) :
    (∑ i, W i).toLinearMap.IsSymmetric := by
  apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
  change star (∑ i, W i) = ∑ i, W i
  rw [star_sum univ W]
  exact sum_congr rfl fun i _ => ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (hw i)

/-- The Gibbs velocity bound for an arbitrary observable at each site. -/
theorem pair_chernoff {U : Fin N → Fin N → Op N} {W : Fin N → Op N} (hn : 0 < N)
    (hu : ∀ i j, Supported {i,j} (U i j)) (hs : ∀ i j, (U i j).toLinearMap.IsSymmetric)
    (hk : 0 ≤ K) (hl : 0 ≤ L) (hr : ∀ i, ∑ j, ‖U i j‖ ≤ K) (hc : ∀ j, ∑ i, ‖U i j‖ ≤ L)
    (hw : ∀ i, Supported {i} (W i)) (hx : ∀ i, (W i).toLinearMap.IsSymmetric)
    (hj : 0 ≤ J) (hb : ∀ i, ‖W i‖ ≤ J) (hβ : 0 < β) (x : ℝ) :
    let H := ∑ i, ∑ j, U i j
    let X := ∑ i, W i
    Real.log (mean (NormedSpace.exp ((-β:ℂ) • H)) (expo (Complex.I • comm H X) (x:ℂ))) ≤
      logZ H β + localCost 2 β (K+L)*J^2*N*x^2 :=
  local_chernoff (site_symmetric fun i => site_symmetric (hs i)) (site_symmetric hx)
    (pair_expansion U hu hk hl hr hc) (site_expansion W hw hj hb) (by exact_mod_cast hn) hβ x


end Squeezing.GraphEnergy.TorqueChernoff
