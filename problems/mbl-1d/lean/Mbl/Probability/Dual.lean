module

public import Mathlib.Algebra.DualNumber
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.Ring

/-!
# Determinants with a first-order perturbation

For a matrix of overlaps, the single-particle energy identity changes a
perturbation of each entry into a row and a column scaling. Taking the
determinant therefore sums the energies. The calculation works over
any commutative ring, including one that already records derivatives.
-/

@[expose] public section

open Finset Matrix TrivSqZeroExt

namespace Mbl.Probability

variable {R I : Type*}

/-- A compact notation for a value with its first-order coefficient. -/
def dual (r v : R) : DualNumber R := (r, v)

@[simp] theorem dual_fst (r v : R) : (dual r v).fst = r := rfl
@[simp] theorem dual_snd (r v : R) : (dual r v).snd = v := rfl

namespace dual

variable [CommRing R]

lemma prod_one (T : Finset I) (f : I → R) :
    ∏ i ∈ T, dual 1 (f i) = dual 1 (∑ i ∈ T, f i) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    simp only [prod_empty, sum_empty]
    rfl
  | @insert i U hi ih =>
    rw [prod_insert hi, sum_insert hi, ih]
    apply TrivSqZeroExt.ext
    · simp
    · simp only [DualNumber.snd_mul, dual_fst, dual_snd, one_mul, mul_one, add_comm]

/-- Change the size of the perturbation. -/
def scale (c : R) : DualNumber R →+* DualNumber R where
  toFun x := dual x.fst (c * x.snd)
  map_one' := by
    apply TrivSqZeroExt.ext <;> simp
  map_mul' := by
    intro x y
    apply TrivSqZeroExt.ext
    · simp
    · simp only [DualNumber.snd_mul, dual_fst, dual_snd]
      ring
  map_zero' := by
    apply TrivSqZeroExt.ext <;> simp
  map_add' := by
    intro x y
    apply TrivSqZeroExt.ext <;> simp [mul_add]

variable [Fintype I] [DecidableEq I]

lemma det_fst (A : Matrix I I (DualNumber R)) :
    A.det.fst = (Matrix.of fun i j => (A i j).fst).det :=
  (fstHom R R R).toRingHom.map_det A

/-- The two off-diagonal factors belonging to any nonidentity
permutation already make its determinant term vanish. -/
theorem det_unit (A : Matrix I I (DualNumber R))
    (hA : ∀ i j, (A i j).fst = if i = j then 1 else 0) :
    A.det = dual 1 (∑ i, (A i i).snd) := by
  rw [det_apply, sum_eq_single (1 : Equiv.Perm I)]
  · rw [map_one, one_smul, ← prod_one]
    apply prod_congr rfl
    intro i _
    apply TrivSqZeroExt.ext <;> simp [hA]
  · intro σ _ hσ
    obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
      by_contra! h
      exact hσ (Equiv.ext h)
    have hj : σ (σ i) ≠ σ i := σ.injective.ne hi
    have hz : A (σ i) i * A (σ (σ i)) (σ i) = 0 := by
      apply TrivSqZeroExt.ext
      · simp [hA, hi]
      · simp only [DualNumber.snd_mul, hA, ite_eq_right hi, ite_eq_right hj, zero_mul,
          mul_zero, add_zero, snd_zero]
    rw [← mul_prod_erase _ _ (mem_univ i),
      ← mul_prod_erase _ _ (mem_erase.mpr ⟨hi, mem_univ _⟩),
      ← mul_assoc, hz, zero_mul, smul_zero]
  · simp

/-- An entrywise relation for one-body energies induces the same
relation for the determinant, with each energy replaced by its sum. -/
theorem det_energy (A : Matrix I I (DualNumber R)) (u v : I → R) (t : R)
    (hA : ∀ i j, t * (A i j).snd = (u j - v i) * (A i j).fst) :
    t * A.det.snd = ((∑ j, u j) - ∑ i, v i) * A.det.fst := by
  have he : (scale t).mapMatrix A = diagonal (fun i => dual 1 (-v i)) *
      (scale 0).mapMatrix A * diagonal (fun j => dual 1 (u j)) := by
    ext i j
    all_goals
      simp only [mul_diagonal, diagonal_mul, RingHom.mapMatrix_apply, Matrix.map_apply,
        scale, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        fst_mul, DualNumber.snd_mul, dual_fst, dual_snd, hA]
      ring
  have hd := congrArg Matrix.det he
  rw [← RingHom.map_det, det_mul, det_mul, det_diagonal, det_diagonal, ← RingHom.map_det,
    prod_one, prod_one, sum_neg_distrib] at hd
  have h := congrArg TrivSqZeroExt.snd hd
  simp only [scale, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    fst_mul, DualNumber.snd_mul, dual_fst, dual_snd] at h
  rw [h]
  ring

end dual

end Mbl.Probability
