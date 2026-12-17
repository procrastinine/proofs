import Kpz.ThermalState.Limit
import Kpz.ThermalState.StripDecay
import Kpz.YangianEnergy.ChangeBasis

/-!
# A canonical covariance and a finite-volume boost identity

When a field W commutes with H, its canonical pairing is the ordinary
covariance. If W differs from the generator of a conjugation by a seam
observable, the two derivatives differ by the canonical covariance of
that seam observable.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Yangian Kpz.ThermalState
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace Kpz.Yangian.Periodic

open MeasureTheory

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (H : Mat ι)

lemma kubo_add (X Y A : Mat ι) :
    kubo H 1 (X+Y) A = kubo H 1 X A + kubo H 1 Y A := by
  have he (t : ℝ) : strip H 1 (X+Y) A t = strip H 1 X A t + strip H 1 Y A t := by
    simp only [strip, imaginary, Matrix.mul_add, Matrix.add_mul, gibbs_add]
  rw [kubo, funext he, intervalIntegral.integral_add
    ((continuous_strip H X A 1).intervalIntegrable _ _)
    ((continuous_strip H Y A 1).intervalIntegrable _ _)]
  rfl

def canonical (A : Mat ι) : Mat ι →ₗ[ℂ] ℂ where
  toFun X := kubo H 1 X A - gibbs H 1 X * gibbs H 1 A
  map_add' X Y := by rw [kubo_add, gibbs_add, add_mul]; abel
  map_smul' z X := by rw [kubo_smul, gibbs_smul, RingHom.id_apply, smul_eq_mul, mul_sub, mul_assoc]

theorem canonical_bound {n d : ℕ} (H X A : Obs d n) {D : ℝ}
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, ‖connected H 1 (imaginary H t X) A‖ ≤ D) :
    ‖canonical H A X‖ ≤ D := by
  have h₀ : IntervalIntegrable (strip H 1 X A) volume 0 1 := (continuous_strip H X A 1).intervalIntegrable 0 1
  have h₁ : IntervalIntegrable (fun _ => gibbs H 1 X * gibbs H 1 A) volume 0 1 :=
    intervalIntegrable_const
  have he : canonical H A X = ∫ t in (0:ℝ)..1,
      strip H 1 X A t - gibbs H 1 X * gibbs H 1 A := by
    rw [intervalIntegral.integral_sub h₀ h₁, intervalIntegral.integral_const,
      sub_zero, one_smul]
    rfl
  rw [he]
  apply norm_unit_integral_le
  intro t ht
  simpa only [strip, mul_one, connected, gibbs_imaginary] using h t ht

theorem canonical_change (e : ι ≃ κ) (A X : Mat ι) :
    canonical (reindex e e H) (reindex e e A) (reindex e e X) = canonical H A X := by
  have he (t : ℝ) :
      strip (reindex e e H) 1 (reindex e e X) (reindex e e A) t = strip H 1 X A t := by
    rw [strip, strip, imaginary, imaginary, weight_change, weight_change,
      ← product_change, ← product_change, ← product_change, gibbs_change]
  simp only [canonical, LinearMap.coe_mk, AddHom.coe_mk, kubo, gibbs_change, he]

variable {H} {B W R : Mat ι} {z : ℂ}

theorem canonical_boost (hc : Commute H W) (hb : spinDeriv H B = W - z • R) (A : Mat ι) :
    connected H 1 W A + gibbs H 1 (spinDeriv B A) = z * canonical H A R := by
  have hw : canonical H A W = connected H 1 W A := by
    change kubo H 1 W A - _ = _
    rw [kubo_of_commute _ _ _ _ hc]
    rfl
  have he : canonical H A (spinDeriv H B) = -gibbs H 1 (spinDeriv B A) := by
    change kubo H 1 (spinDeriv H B) A - _ = _
    rw [gibbs_spinDeriv H H B 1 (Commute.refl _), zero_mul, sub_zero]
    simpa using kubo_commutator H B A 1
  rw [hb, map_sub, map_smul, smul_eq_mul, hw] at he
  linear_combination he

end Kpz.Yangian.Periodic
