import Kpz.YangianEnergy.PeriodicVariance
import Kpz.ThermalHierarchy.Tilt

/-!
# Changes of basis and scalar shifts in a tilted Gibbs state

Relabelling the basis preserves Gibbs expectations. Centering the
tilt adds only a scalar to the energy and leaves the tilted variance
unchanged. Both facts are exact at finite volume.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Yangian Kpz.ThermalState
open scoped Matrix.Norms.Frobenius MatrixOrder ComplexOrder

namespace Kpz.Yangian.Periodic

open Kpz.ThermalHierarchy

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  (e : ι ≃ κ) (H W : Mat ι) (β : ℝ)

omit [DecidableEq ι] [DecidableEq κ] in
lemma trace_change : trace (reindex e e H) = trace H :=
  Equiv.sum_comp e.symm (fun i => H i i)

lemma weight_change : weight (reindex e e H) β = reindex e e (weight H β) := by
  have h := NormedSpace.map_exp (reindexAlgEquiv ℂ ℂ e)
    (reindexAlgEquiv ℂ ℂ e).toLinearMap.continuous_of_finiteDimensional (β • (-H))
  rw [← Complex.coe_smul, map_smul, map_neg, coe_reindexAlgEquiv, Complex.coe_smul, Complex.coe_smul] at h
  exact h.symm

lemma product_change (A : Mat ι) :
    reindex e e (H * A) = reindex e e H * reindex e e A :=
  map_mul (reindexAlgEquiv ℂ ℂ e) _ _

theorem gibbs_change :
    gibbs (reindex e e H) β (reindex e e W) = gibbs H β W := by
  rw [gibbs, gibbs, partition, partition, weight_change, ← product_change,
    trace_change, trace_change]

theorem tilt_change (s : ℝ) :
    connected (tilt (reindex e e H) β (reindex e e W) s) 1 (reindex e e W) (reindex e e W) =
      connected (tilt H β W s) 1 W W := by
  have ht : tilt (reindex e e H) β (reindex e e W) s = reindex e e (tilt H β W s) := by
    ext i j
    simp only [tilt, reindex_apply, submatrix_apply, Matrix.add_apply, Matrix.smul_apply]
  rw [ht, connected, ← product_change, gibbs_change, gibbs_change, connected]

lemma scalar_exp (z : ℂ) : NormedSpace.exp (z • (1 : Mat ι)) =
    Complex.exp z • (1 : Mat ι) := by
  have h := NormedSpace.algebraMap_exp_comm (𝔸 := Mat ι) z
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
    ← Complex.exp_eq_exp_ℂ] at h
  exact h.symm

lemma scalar_weight (z : ℂ) : weight (H - z • 1) 1 = Complex.exp z • weight H 1 := by
  rw [weight, weight, one_smul, one_smul, neg_sub, sub_eq_add_neg,
    Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left z), scalar_exp,
    smul_mul_assoc, one_mul]

theorem scalar_gibbs (z : ℂ) : gibbs (H - z • 1) 1 W = gibbs H 1 W := by
  rw [gibbs, gibbs, partition, partition, scalar_weight, smul_mul_assoc, trace_smul, trace_smul,
    smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ (Complex.exp_ne_zero _)]

variable [Nonempty ι]

theorem tilt_center (hh : Hᴴ = H) (hw : Wᴴ = W) (s : ℝ) :
    connected (tilt H β (ThermalState.centered H β W) s) 1
      (ThermalState.centered H β W) (ThermalState.centered H β W) =
      connected (tilt H β W s) 1 W W := by
  let z := gibbs H β W
  have he : tilt H β (ThermalState.centered H β W) s =
      tilt H β W s - ((s : ℂ) * z) • 1 := by
    rw [tilt, tilt, ThermalState.centered, smul_sub, ← add_sub_assoc,
      ← Complex.coe_smul s (gibbs H β W • _), smul_smul]
  rw [he, connected, scalar_gibbs, scalar_gibbs, ← connected]
  have hx : (ThermalState.centered H β W)ᴴ = ThermalState.centered H β W := by
    rw [ThermalState.centered, conjTranspose_sub, conjTranspose_smul, Complex.star_def,
      ThermalTransport.gibbs_star _ _ _ hh, hw, conjTranspose_one]
  have h := ThermalTransport.Weighted.covariance_center _ 1 W (tilt_herm hh hw β s) z
  change ThermalTransport.covariance _ (ThermalState.centered H β W)
    (ThermalState.centered H β W) _ = _ at h
  rw [ThermalTransport.covariance, ThermalTransport.covariance, hx, hw] at h
  exact h

end Kpz.Yangian.Periodic
