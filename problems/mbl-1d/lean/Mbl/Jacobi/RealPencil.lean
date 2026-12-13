module

public import Mbl.Jacobi.MinMax
public import Mbl.Probability.Crossing

/-!
# Real symmetric pencils with complex spectral coordinates

An elementary quadratic-form estimate gives continuity of ordered
labels under arbitrary entrywise perturbations. The same real basis
then serves both for recurrences on sites and as a complex unitary
diagonalization for the resampling estimates.
-/

@[expose] public section
noncomputable section

open Matrix Finset Filter Function
open scoped Topology

namespace Mbl

open Probability Memory

variable {I J : Type*} [Fintype J] [DecidableEq J] {A B : Matrix J J ℝ}

namespace Localization.Modes

variable (U : Modes A)

/-- A real mode as a complex normalized eigenstate. -/
def complexState (a : J) : State (A.map Complex.ofReal) where
  energy := U.energy a
  vec := fun i => U.entry a i
  unit := by
    have h := congrArg Complex.ofReal (U.orthogonal a a)
    simpa [dotProduct, Pi.star_apply] using h
  eigen := by
    ext i
    have h := congrArg Complex.ofReal (congrFun (U.eigen a) i)
    simpa [mulVec, dotProduct] using h

theorem complexLevels : HasLevels (A.map Complex.ofReal) U.energy := by
  let W : Matrix J J ℂ := Matrix.of fun i a => U.entry a i
  have hw : star W * W = 1 := by
    ext a b
    have h := congrArg Complex.ofReal (U.orthogonal a b)
    simpa [star_eq_conjTranspose, Matrix.mul_apply, W, Matrix.one_apply, apply_ite] using h
  have he : A.map Complex.ofReal * W = W * realDiag U.energy := by
    ext i a
    rw [realDiag, mul_diagonal, mul_comm]
    exact congrFun (U.complexState a).eigen i
  refine ⟨W,Matrix.mem_unitaryGroup_iff'.mpr hw,?_⟩
  rw [coords, Matrix.mul_assoc, he, ← Matrix.mul_assoc, hw, Matrix.one_mul]

end Localization.Modes

namespace Jacobi

omit [DecidableEq J] in
private lemma quadratic_le (A B : Matrix J J ℝ) (z : J → ℝ) :
    z ⬝ᵥ A *ᵥ z ≤ z ⬝ᵥ B *ᵥ z +
      (∑ i, ∑ j, |A i j - B i j|) * (z ⬝ᵥ z) := by
  have hs (i : J) : z i ^ 2 ≤ z ⬝ᵥ z := by
    simp only [dotProduct, ← sq]
    exact single_le_sum (f := fun j => z j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have hz (i j : J) : |z i * z j| ≤ z ⬝ᵥ z := by
    rw [abs_le]
    constructor <;> nlinarith [hs i, hs j, sq_nonneg (z i + z j), sq_nonneg (z i - z j)]
  rw [← sub_le_iff_le_add', ← dotProduct_sub, ← Matrix.sub_mulVec]
  change ∑ i, z i * (∑ j, (A - B) i j * z j) ≤ _
  simp only [Matrix.sub_apply, sum_mul, mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have hh := mul_le_mul_of_nonneg_left (hz i j) (abs_nonneg (A i j - B i j))
  rw [← abs_mul] at hh
  simpa only [dotProduct, mul_sum, mul_left_comm, mul_comm, mul_assoc] using
    (le_abs_self _).trans hh

theorem eigenvalue_difference (hA : A.IsHermitian) (hB : B.IsHermitian) (j : J) :
    |hA.eigenvalues j - hB.eigenvalues j| ≤ ∑ i, ∑ k, |A i k - B i k| := by
  have ha := eigenvalue_le hA hB _ (quadratic_le A B) j
  have hb := eigenvalue_le hB hA _ (quadratic_le B A) j
  simp_rw [abs_sub_comm (B _ _)] at hb
  rw [abs_sub_le_iff]
  constructor <;> linarith

theorem continuous_eigenvalue {X : Type*} [TopologicalSpace X] {H : X → Matrix J J ℝ}
    (hH : Continuous H) (hh : ∀ x, (H x).IsHermitian) (j : J) :
    Continuous fun x => (hh x).eigenvalues j := by
  rw [continuous_iff_continuousAt]
  intro x
  have hc : Continuous (fun y => ∑ i, ∑ k, |H y i k - H x i k|) := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ => ?_
    exact ((hH.matrix_elem _ _).sub continuous_const).abs
  have ht : Tendsto (fun y => ∑ i, ∑ k, |H y i k - H x i k|) (𝓝 x) (𝓝 0) := by
    simpa using (hc.continuousAt (x := x)).tendsto
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => dist_nonneg) (fun y => by rw [Real.dist_eq]; exact eigenvalue_difference (hh y) (hh x) j)

/-- Affine dependence on the physical fields, in the original real
matrices. -/
structure RealPencil (I J : Type*) [DecidableEq I] [Fintype J] [DecidableEq J] where
  H : (I → ℝ) → Matrix J J ℝ
  B : I → Matrix J J ℝ
  hermitian : ∀ x, (H x).IsHermitian
  continuous : Continuous H
  line : ∀ x i t, H (update x i t) = H x + (t - x i) • B i

variable [DecidableEq I] (P : RealPencil I J)

def RealPencil.block : SpectralBlock I J where
  H := fun x => (P.H x).map Complex.ofReal
  B := fun i => (P.B i).map Complex.ofReal
  levels := fun x => (P.hermitian x).eigenvalues
  spectrum x := (Localization.spectral (P.hermitian x)).complexLevels
  continuous := P.continuous.matrix_map Complex.continuous_ofReal
  continuous_levels := continuous_eigenvalue P.continuous P.hermitian
  line x i t := by
    rw [P.line]
    ext
    simp

def RealPencil.window (s : Finset J) : RealPencil I s where
  H := fun x => (P.H x).submatrix Subtype.val Subtype.val
  B := fun i => (P.B i).submatrix Subtype.val Subtype.val
  hermitian x := (P.hermitian x).submatrix _
  continuous := continuous_matrix fun i j => P.continuous.matrix_elem _ _
  line x i t := by rw [P.line]; rfl

end Jacobi

end Mbl
