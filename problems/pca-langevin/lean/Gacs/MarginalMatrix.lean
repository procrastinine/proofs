import Gacs.CorrelationMatrix

/-!
# Partial traces and local changes of basis

Both partial traces are defined by summing matrix entries. Testing with
single-factor observables shows how they transform under local unitaries.
The rearranged matrix also transforms by left and right multiplication.
-/

noncomputable section
namespace Gacs.Correlation
open Matrix Finset
open scoped ComplexConjugate Kronecker

variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def fstState (R : Matrix (I × J) (I × J) ℂ) : Matrix I I ℂ :=
  Matrix.of fun i k => ∑ j, R (i,j) (k,j)

def sndState (R : Matrix (I × J) (I × J) ℂ) : Matrix J J ℂ :=
  Matrix.of fun j l => ∑ i, R (i,j) (i,l)

variable (R : Matrix (I × J) (I × J) ℂ)

omit [DecidableEq I] [DecidableEq J] [Fintype I] in
theorem fst_hermitian (h : R.IsHermitian) : (fstState R).IsHermitian := by
  ext i k
  rw [conjTranspose_apply]
  simp only [fstState,Matrix.of_apply,star_sum]
  exact sum_congr rfl fun j _ => by rw [← conjTranspose_apply,h.eq]

omit [DecidableEq I] [DecidableEq J] [Fintype J] in
theorem snd_hermitian (h : R.IsHermitian) : (sndState R).IsHermitian := by
  ext j l
  rw [conjTranspose_apply]
  simp only [sndState,Matrix.of_apply,star_sum]
  exact sum_congr rfl fun i _ => by rw [← conjTranspose_apply,h.eq]

omit [DecidableEq I] in
theorem trace_fst (X : Matrix I I ℂ) :
    (R * (X ⊗ₖ (1 : Matrix J J ℂ))).trace = (fstState R * X).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    kronecker_apply,Matrix.one_apply,mul_ite,mul_one,mul_zero,Fintype.sum_ite_eq',
    fstState,Matrix.of_apply,sum_mul]
  exact sum_congr rfl fun _ _ => sum_comm

omit [DecidableEq J] in
theorem trace_snd (Y : Matrix J J ℂ) :
    (R * ((1 : Matrix I I ℂ) ⊗ₖ Y)).trace = (sndState R * Y).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,
    kronecker_apply,Matrix.one_apply,ite_mul,one_mul,zero_mul,mul_ite,mul_zero,
    sndState,Matrix.of_apply,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp

theorem trace_ext {X Y : Matrix I I ℂ} (h : ∀ A : Matrix I I ℂ, (X*A).trace = (Y*A).trace) :
    X = Y := by
  ext i j
  simpa [trace_mul_single] using h (Matrix.single j i 1)

omit [DecidableEq I] in
theorem cycle (L A X : Matrix I I ℂ) :
    (L * A * Lᴴ * X).trace = (A * (Lᴴ * X * L)).trace := by
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm L]
  simp only [Matrix.mul_assoc]

theorem fst_change (U : Matrix I I ℂ) (V : Matrix J J ℂ) (hv : Vᴴ * V = 1) :
    fstState ((U ⊗ₖ V) * R * (U ⊗ₖ V)ᴴ) = U * fstState R * Uᴴ := by
  apply trace_ext
  intro X
  rw [← trace_fst,cycle,conjTranspose_kronecker,← mul_kronecker_mul,← mul_kronecker_mul,
    Matrix.mul_one,hv,trace_fst,cycle]

theorem snd_change (U : Matrix I I ℂ) (V : Matrix J J ℂ) (hu : Uᴴ * U = 1) :
    sndState ((U ⊗ₖ V) * R * (U ⊗ₖ V)ᴴ) = V * sndState R * Vᴴ := by
  apply trace_ext
  intro Y
  rw [← trace_snd,cycle,conjTranspose_kronecker,← mul_kronecker_mul,← mul_kronecker_mul,
    Matrix.mul_one,hu,trace_snd,cycle]

def double (U : Matrix I I ℂ) : Matrix (I × I) (I × I) ℂ :=
  Matrix.of fun x y => U x.1 y.1 * conj (U x.2 y.2)

omit [DecidableEq I] [DecidableEq J] in
theorem regroup_change (U : Matrix I I ℂ) (V : Matrix J J ℂ) :
    regroup ((U ⊗ₖ V) * R * (U ⊗ₖ V)ᴴ) = double U * regroup R * (double V)ᵀ := by
  ext ⟨i,k⟩ ⟨j,l⟩
  simp only [regroup,Matrix.of_apply,Matrix.mul_apply,Fintype.sum_prod_type,conjTranspose_apply,
    Matrix.transpose_apply,kronecker_apply,Complex.star_def,map_mul,double,sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [DecidableEq I] [DecidableEq J] in
theorem rank_change (U : Matrix I I ℂ) (V : Matrix J J ℂ) :
    (regroup ((U ⊗ₖ V) * R * (U ⊗ₖ V)ᴴ)).rank ≤ (regroup R).rank := by
  rw [regroup_change]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

end Gacs.Correlation
