import Kpz.Experiment.MeasurementReflection
import Kpz.Experiment.MeasurementSymmetry
import Kpz.Experiment.MeasurementMarginal
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! Equilibrium transfer records for arbitrary measurement times on the finite SWAP chain. -/
noncomputable section
open Matrix Finset MeasureTheory Unitary
namespace Kpz.Experiment

open Kpz.Setting
open Kpz.Lax
variable {d : ℕ} [NeZero d] {q : Matrix (Fin d) (Fin d) ℂ}

/-- Spatial reflection as a unitary on the ordinary spin Hilbert space. -/
private def reverseSpin (d L : ℕ) [NeZero d] : unitary (Matrix (Cfg d L) (Cfg d L) ℂ) :=
  ⟨(Equiv.Perm.permMatrix ℂ (revC (d := d) L)), by
    rw [Matrix.mem_unitaryGroup_iff]
    change ((Equiv.Perm.permMatrix ℂ (revC (d := d) L))) * ((Equiv.Perm.permMatrix ℂ (revC (d := d) L)))ᴴ = 1
    rw [conjTranspose_permMatrix,←permMatrix_mul,inv_mul_cancel,permMatrix_one]⟩

private lemma reverseSpin_conj {L : ℕ} (B : Matrix (Cfg d L) (Cfg d L) ℂ) :
    conjStarAlgAut ℂ _ (reverseSpin d L) B = rv B := by
  change (Equiv.Perm.permMatrix ℂ (revC (d := d) L)) * B * ((Equiv.Perm.permMatrix ℂ (revC (d := d) L)))ᴴ = _
  rw [conjTranspose_permMatrix,PEquiv.toMatrix_toPEquiv_mul,PEquiv.mul_toMatrix_toPEquiv]
  rfl

private lemma rv_total (L : ℕ) : rv (prefixCharge q L L)=prefixCharge q L L := by
  rw [prefix_full,rv_sum]
  simp only [rv_loc]
  exact Equiv.sum_comp Fin.revPerm (fun i => loc i q)

/-- Measuring the left half of the chain at the specified times, with the tracial initial state.
The open chain has sites from 1 − N through N. Each signed increment is initial minus final charge. -/
def finiteTransferRecord (hH : qᴴ=q) (N : ℕ) {m : ℕ} (t : Fin (m+1) → ℝ) : Measure (Fin m → ℝ) :=
  let hA := leftCharge_hermitian hH N
  recordLaw (traceDensity (Cfg d (2*N))) (fun b : outcomeValues hA => outcomeProj hA b)
    Subtype.val (fun i => spinUnitary d (2*N) (-(t i.succ-t i.castSucc)))

/-- Simultaneously reversing the signs preserves the full normalized measurement law. -/
theorem finiteTransferRecord_symmetric (hH : qᴴ=q) (N : ℕ) {m : ℕ} (t : Fin (m+1) → ℝ) :
    IsProbabilityMeasure (finiteTransferRecord hH N t) ∧
      (finiteTransferRecord hH N t).map Neg.neg = finiteTransferRecord hH N t := by
  let T := prefixCharge q (2*N) (2*N)
  have hT : T.IsHermitian := by
    change (prefixCharge q (2*N) (2*N))ᴴ = _
    simp only [T,prefix_full,conjTranspose_sum,conjTranspose_loc,hH]
  let V := fun i : Fin m =>
    (⟨spinUnitary d (2*N) (-(t i.succ-t i.castSucc)),spinUnitary_mem_unitary _⟩ :
      unitary (Matrix (Cfg d (2*N)) (Cfg d (2*N)) ℂ))
  refine measured_record_probability_and_sign hT (leftCharge_hermitian hH N) (commute_total_left q N)
    (reverseSpin d (2*N)) ?_ ?_ traceDensity_pos traceDensity_trace ?_ V ?_ ?_
  · rw [reverseSpin_conj]; exact rv_total _
  · rw [reverseSpin_conj]; exact rv_left_charge q N
  · rw [conjStarAlgAut_apply,traceDensity,Matrix.mul_smul,mul_one,Matrix.smul_mul,
      Unitary.mul_star_self_of_mem (reverseSpin d (2*N)).property]
  · intro i
    exact (((totalCharge_commutes q).smul_right Complex.I).smul_right _).exp_right
  · intro i; rw [reverseSpin_conj]; exact rv_unitary _

/-- The marginal for two consecutive measurement times is the ordinary two-measurement
transfer law at their elapsed time. -/
theorem finiteTransferRecord_marginal (hH : qᴴ=q) (N : ℕ) {m : ℕ}
    (t : Fin (m+1) → ℝ) (i : Fin m) :
    (finiteTransferRecord hH N t).map (fun v => v i) = finiteTransferLaw hH N (t i.succ - t i.castSucc) :=
  measured_record_marginal (leftCharge_hermitian hH N) _
    (fun _ => Unitary.star_mul_self_of_mem (spinUnitary_mem_unitary _))
    (fun _ => Unitary.mul_star_self_of_mem (spinUnitary_mem_unitary _)) i

end Kpz.Experiment
