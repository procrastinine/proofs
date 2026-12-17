import Kpz.ThermalRegister.CurrentFunctional
import Kpz.ThermalCurrent.MarkedFactor

/-!
# The marked Fourier functional on a register

The endpoint phase depends on the mark, while the observable on
the register is arbitrary. For any fixed register density, summing
against the law of the complete marked blocks is a continuous linear
operation.
-/

noncomputable section
open Matrix Finset Kpz.Lax Kpz.LaxFamily Kpz.Yangian Kpz.CurrentBound Kpz.Rows Kpz.Setting
open Kpz.ThermalCurrent Kpz.ThermalTransport.Auxiliary Kpz.ThermalState Kpz.Rows.Finite
open Kpz.ThermalVertex Kpz.ThermalCurrent.Sparse
open scoped Matrix.Norms.L2Operator Kronecker

namespace Kpz.ThermalRegister.Response

variable {N d n : ℕ} {G : LieAlg N} {α : Type} [Fintype α] [DecidableEq α]
    {V : Rep G (Fin d)} {i : Fin n} {M : Joint α d n} {E : Finset (Fin n)}

open Kpz.ThermalState.Block Filter Topology
open scoped MatrixOrder ComplexOrder

variable [NeZero d] {η : Bond d} {h : Two d} {σ β : ℝ} {v y : Fin N → ℝ}

variable [Nonempty α] (η : Bond d) (β : ℝ) (L : Law) (R : Gate α d) (H : Mat α)
    (j : Obs d 2) (k : ℝ) (Z : Mat α)

def localPair (m : Mark) :=
  markedPair η β j (fun n => vertexMoment (registerSweep R Z n) H) m

def summand (m : Mark) :=
  ph k (Mark.endpoint m) * ((L.mark m:ℂ) * localPair η β R H j Z m)

lemma pair_norm (m : Mark) :
    ‖localPair η β R H j Z m‖ ≤ ‖j‖ * (‖H‖ * ‖Z‖) := by
  have hb (n : ℕ) :
      ‖vertexMoment (registerSweep R Z n) H‖ ≤ ‖H‖ * ‖Z‖ * (n:ℝ)^0 := by
    rw [pow_zero,mul_one,vertexMoment_apply]
    exact (norm_ptrA _).trans ((norm_mul_le _ _).trans
      (mul_le_mul (norm_register H) (norm_spin R Z n) (norm_nonneg _) (norm_nonneg _)))
  simpa only [localPair,pow_zero,mul_one] using markedPair_norm η β j hb m

lemma summable : Summable (summand η β L R H j k Z) := by
  apply Summable.of_norm_bounded (L.mark_summable.mul_right (‖j‖ * (‖H‖ * ‖Z‖)))
  intro m
  rw [summand,norm_mul,norm_ph,one_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (L.mark_pos _)]
  exact mul_le_mul_of_nonneg_left (pair_norm η β R H j Z m) (L.mark_pos _).le

def marked : Mat α →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Z => ∑' m, summand η β L R H j k Z m
      map_add' := by
        intro X Y
        rw [← (summable η β L R H j k X).tsum_add (summable η β L R H j k Y)]
        apply tsum_congr
        intro m
        simp only [summand,localPair,markedPair,registerSweep,vertexMoment_apply,map_add,
          Matrix.add_mul,Kpz.Rows.ptrA_add,ntr_add,mul_add]
      map_smul' := by
        intro c X
        rw [RingHom.id_apply,smul_eq_mul,← tsum_mul_left]
        apply tsum_congr
        intro m
        simp only [summand,localPair,markedPair,registerSweep,vertexMoment_apply,map_smul,
          Matrix.smul_mul,Matrix.mul_smul,Kpz.Rows.ptrA_smul,ntr_smul]
        ring }

theorem marked_hasSum :
    HasSum (summand η β L R H j k Z) (marked η β L R H j k Z) :=
  (summable η β L R H j k Z).hasSum

lemma marked_at_zero :
    HasSum (fun m => (L.mark m:ℂ) * localPair η β R H j Z m)
      (marked η β L R H j 0 Z) := by
  refine (marked_hasSum η β L R H j 0 Z).congr_fun fun m => ?_
  simp [summand,ph]

end Kpz.ThermalRegister.Response

