module

public import Mbl.Heisenberg.Preparation.Frame
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# A trace formula for simultaneous gaps and slopes

In a cluster of n levels let xᵢ be the energies and dᵢ their velocities.
Use the tensor square of a Vandermonde matrix to test the ordered pairs.
This gives a determinant in power traces with no division at a collision.
Its factorization contains all energy and velocity differences.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg

open Finset Matrix Mbl.Memory
open scoped Matrix.Norms.L2Operator
open scoped Kronecker

namespace Spectral

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The power moments of a list of levels, possibly weighted by a list
of slopes. -/
def moment (x : Fin n → ℂ) (p : ℕ) := ∑ i, x i ^ p

def weighted (x d : Fin n → ℂ) (p : ℕ) := ∑ i, x i ^ p * d i

/-- Off-diagonal weights record the slope differences. The unit diagonal
removes the comparisons of each level with itself. -/
def pairWeight (d : Fin n → ℂ) (i : Fin n × Fin n) : ℂ :=
  (d i.1 - d i.2) + if i.1 = i.2 then 1 else 0

/-- This matrix uses only traces of powers. The last moment provides
the correction to the diagonal of the weight matrix. -/
def pairs (n : ℕ) (m w : ℕ → ℂ) : Mat (Fin n × Fin n) :=
  Matrix.of fun i j =>
    w (i.1.val + j.1.val) * m (i.2.val + j.2.val) -
    m (i.1.val + j.1.val) * w (i.2.val + j.2.val) +
    m ((i.1.val + j.1.val) + (i.2.val + j.2.val))

lemma pairs_factor (x d : Fin n → ℂ) :
    pairs n (moment x) (weighted x d) =
      (vandermonde x ⊗ₖ vandermonde x)ᵀ * diagonal (pairWeight d) *
      (vandermonde x ⊗ₖ vandermonde x) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [pairs,Matrix.of_apply,mul_diagonal,transpose_apply,
    kroneckerMap_apply,vandermonde_apply,Fintype.sum_prod_type, pairWeight,moment,weighted]
  rw [sum_mul_sum,sum_mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_sub_distrib,show x k ^ (i.1.val+j.1.val+(i.2.val+j.2.val)) =
      ∑ l, if k=l then x k ^ (i.1.val+j.1.val+(i.2.val+j.2.val)) else 0 by simp,
    ← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  simp only [pow_add]
  by_cases he : k = l
  · subst l
    rw [ite_eq_left rfl,ite_eq_left rfl]
    ring
  rw [ite_eq_right he,ite_eq_right he]
  ring

lemma pairs_det (x d : Fin n → ℂ) :
    (pairs n (moment x) (weighted x d)).det =
      (vandermonde x).det^(4*n) * ∏ i, pairWeight d i := by
  rw [pairs_factor,det_mul,det_mul,det_transpose,det_diagonal,det_kronecker,
    Fintype.card_fin,Nat.mul_comm 4 n,pow_mul]
  ring

/-- For a matrix H, a projection P onto n levels, and an infinitesimal
perturbation B, this scalar tests both gaps and their first derivatives.
It makes sense even where the individual roots cannot be continued. -/
def test (n : ℕ) (P H B : Mat ι) : ℂ :=
  (pairs n (fun m => trace (P * H^m)) (fun m => trace (P * H^m * B))).det

lemma coords_pow {A U : Mat ι} (hu : U ∈ unitary (Mat ι)) (m : ℕ) :
    coords U (A^m) = (coords U A)^m := by
  induction m with
  | zero => rw [pow_zero,pow_zero,coords_one hu]
  | succ m ih => rw [pow_succ,pow_succ,coords_mul hu,ih]

lemma realDiag_pow (e : ι → ℝ) (m : ℕ) :
    (realDiag e)^m = diagonal (fun i => (e i:ℂ)^m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,ih,realDiag,diagonal_mul_diagonal]
    simp only [pow_succ]

namespace Frame

variable {A : Mat ι} (f : Frame A) {s : Finset ι}

/-- Expectation of B in the eigenstate with label i. -/
def slope (B : Mat ι) (i : ι) : ℂ := coords f.U B i i

lemma trace_power (s : Finset ι) (m : ℕ) :
    trace (f.projection s * A^m) = ∑ i ∈ s, (f.E i:ℂ)^m := by
  rw [← coords_trace f.unit,coords_mul f.unit,f.coord_projection,coords_pow f.unit,
    f.diag,realDiag_pow,select_trace_mul]
  simp only [diagonal_apply_eq]

lemma trace_weight (s : Finset ι) (B : Mat ι) (m : ℕ) :
    trace (f.projection s * A^m * B) = ∑ i ∈ s, (f.E i:ℂ)^m * f.slope B i := by
  rw [← coords_trace f.unit,coords_mul f.unit,coords_mul f.unit,f.coord_projection,
    coords_pow f.unit,f.diag,realDiag_pow,Matrix.mul_assoc,select_trace_mul]
  simp only [diagonal_mul,slope]

omit [Fintype ι] [DecidableEq ι] in
lemma list_sum (p : Fin n ≃ ↥s) (g : ι → ℂ) :
    ∑ i ∈ s, g i = ∑ k, g (p k) := by
  rw [← sum_attach,attach_eq_univ]
  exact (Fintype.sum_equiv p _ _ (fun _ => rfl)).symm

lemma test_eq (B : Mat ι) (p : Fin n ≃ ↥s) :
    test n (f.projection s) A B =
      (vandermonde (fun i => (f.E (p i):ℂ))).det^(4*n) *
        ∏ i, pairWeight (fun a => f.slope B (p a)) i := by
  unfold test
  simp_rw [f.trace_power,f.trace_weight,list_sum p]
  exact pairs_det (fun i => f.E (p i)) (fun i => f.slope B (p i))

end Frame

end Spectral

end Mbl.Heisenberg
