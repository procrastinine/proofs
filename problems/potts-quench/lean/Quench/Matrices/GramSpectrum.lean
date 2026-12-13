module

public import Quench.Matrices.HeatLeading

/-!
# Powers of a positive semidefinite transfer

We use a real eigenbasis. Dividing by the largest eigenvalue makes
all eigenvalues lie between zero and one. A maximizing index is
selected before simplicity is known.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Heat

open Matrix

variable {X : Type*} [Fintype X] [DecidableEq X] {A : Matrix X X ℝ}

namespace Gram

variable (h : Gram A)
include h

omit [Fintype X] [DecidableEq X] in
theorem hermitian : A.IsHermitian :=
  (Matrix.conjTranspose_eq_transpose_of_trivial A).trans h.symmetric

def unit (i : X) := (h.hermitian.eigenvectorBasis i).ofLp
def root (i : X) := h.hermitian.eigenvalues i

theorem eigen (i : X) : A *ᵥ h.unit i = h.root i • h.unit i :=
  h.hermitian.mulVec_eigenvectorBasis i

theorem orthogonal (i j : X) : h.unit i ⬝ᵥ h.unit j = if i = j then 1 else 0 := by
  simpa only [unit, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, eq_comm (a := j) (b := i)]
    using h.hermitian.eigenvectorBasis.inner_eq_ite j i

@[simp] theorem norm (i : X) : h.unit i ⬝ᵥ h.unit i = 1 := by simp [h.orthogonal]

omit [DecidableEq X] in
theorem positive_form (v : X → ℝ) : 0 ≤ v ⬝ᵥ (A *ᵥ v) := by
  obtain ⟨_,_,U,rfl⟩ := h
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  exact sum_nonneg fun _ _ => mul_self_nonneg _

theorem root_nonneg (i : X) : 0 ≤ h.root i := by
  have he := h.positive_form (h.unit i)
  rwa [h.eigen, dotProduct_smul, smul_eq_mul, h.norm, mul_one] at he

theorem basis (v : X → ℝ) : ∑ i, (v ⬝ᵥ h.unit i) • h.unit i = v :=
  real_decomposition h.hermitian v

theorem resolution : ∑ i, vecMulVec (h.unit i) (h.unit i) = 1 := by
  apply Matrix.mulVec_injective
  funext x
  rw [Matrix.sum_mulVec, one_mulVec]
  refine (sum_congr rfl fun i _ => ?_).trans (h.basis x)
  rw [Matrix.vecMulVec_mulVec, dotProduct_comm]
  ext j
  simp [mul_comm]

theorem trace_eq (M : Matrix X X ℝ) :
    trace M = ∑ i, h.unit i ⬝ᵥ (M *ᵥ h.unit i) := by
  conv_lhs => rw [← mul_one M, ← h.resolution]
  rw [Matrix.mul_sum, Matrix.trace_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]

theorem power_trace (n : ℕ) : trace (A^n) = ∑ i, h.root i ^ n := by
  rw [h.trace_eq]
  simp only [eigen_power (h.eigen _) n, dotProduct_smul, smul_eq_mul, h.norm, mul_one]

end Gram

structure Peak (A : Matrix X X ℝ) where
  gram : Gram A
  index : X
  largest : ∀ i, gram.root i ≤ gram.root index
  positive : 0 < gram.root index

namespace Peak

theorem exists_of_power [Nonempty X] (h : Gram A) {n : ℕ} (hn : 0 < n)
    (ht : 0 < trace (A ^ n)) : Nonempty (Peak A) := by
  obtain ⟨j,_,hj⟩ := exists_max_image univ h.root univ_nonempty
  refine ⟨⟨h,j,fun i => hj i (mem_univ _),?_⟩⟩
  by_contra! he
  have hz (i) : h.root i = 0 := le_antisymm ((hj i (mem_univ _)).trans he) (h.root_nonneg i)
  simp [h.power_trace, hz, hn.ne'] at ht

variable (P : Peak A)

def high := P.gram.root P.index
def normalized := P.high⁻¹ • A
def ratio (i : X) := P.gram.root i / P.high
abbrev vector (i : X) := P.gram.unit i

theorem high_pos : 0 < P.high := P.positive
theorem ratio_nonneg (i : X) : 0 ≤ P.ratio i := div_nonneg (P.gram.root_nonneg i) P.high_pos.le
theorem ratio_le (i : X) : P.ratio i ≤ 1 :=
  (div_le_one P.high_pos).mpr (P.largest i)

@[simp] theorem ratio_high : P.ratio P.index = 1 := div_self P.high_pos.ne'

theorem eigen (i : X) : P.normalized *ᵥ P.vector i = P.ratio i • P.vector i := by
  rw [normalized, vector, Matrix.smul_mulVec, P.gram.eigen, smul_smul, ratio, div_eq_inv_mul]

theorem power_trace (n : ℕ) : trace (P.normalized^n) = ∑ i, P.ratio i ^ n := by
  rw [normalized, smul_pow, Matrix.trace_smul, smul_eq_mul, P.gram.power_trace, mul_sum]
  simp only [ratio, div_eq_inv_mul, mul_pow]

theorem trace_lower (n : ℕ) : 1 ≤ trace (P.normalized ^ n) := by
  rw [P.power_trace]
  have h := single_le_sum (s := univ) (f := fun i => P.ratio i^n)
    (fun i _ => pow_nonneg (P.ratio_nonneg i) _) (mem_univ P.index)
  simpa using h

theorem trace_pos (n : ℕ) : 0 < trace (P.normalized ^ n) :=
  zero_lt_one.trans_le (P.trace_lower n)

theorem original (n : ℕ) : trace (A ^ n) = P.high^n * trace (P.normalized ^ n) := by
  rw [normalized, smul_pow, trace_smul, smul_eq_mul, ← mul_assoc, ← mul_pow,
    mul_inv_cancel₀ P.high_pos.ne', one_pow, one_mul]

end Peak

end Quench.Heat
