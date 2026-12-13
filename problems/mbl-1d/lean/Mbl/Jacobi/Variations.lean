module

public import Mbl.Jacobi.Frame
public import Mbl.Jacobi.Random

/-!
# First variations of a complete eigenbasis

At simple spectrum the first variation orthogonal to each eigenvector
is obtained by dividing the off-diagonal entries of the perturbation
by the corresponding level differences. For a single-site perturbation
this is exactly the reduced resolvent used in the recovery estimate.
-/

@[expose] public section
noncomputable section

open Matrix Finset Function

namespace Mbl.Jacobi

namespace Frame

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
/-- Reconstruction from the rows of a complete orthonormal frame. -/
lemma reconstruct {u : J → I → ℝ} (hc : ∀ i j, ∑ a, u a i * u a j =
    if i = j then 1 else 0) (v : I → ℝ) :
    ∑ a, (u a ⬝ᵥ v) • u a = v := by
  ext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dotProduct, sum_mul]
  rw [sum_comm]
  have h (j : I) : ∑ a, u a j * v j * u a i = (if i = j then 1 else 0) * v j := by
    rw [← hc, sum_mul]
    exact sum_congr rfl fun a _ => by ring
  simp [h, ite_mul]

variable (e : J → ℝ) (u : J → I → ℝ) (V : Matrix I I ℝ)

def coefficient (a b : J) := (u b ⬝ᵥ V *ᵥ u a) / (e a - e b)

def tangent (a : J) := ∑ b, coefficient e u V a b • u b

/-- The diagonal part gives energy rates and the off-diagonal part
determines the rotation of the eigenframe. -/
def data : FrameData I J := (e, fun a => u a ⬝ᵥ V *ᵥ u a, u, tangent e u V)

omit [DecidableEq I] in
lemma dot_tangent (ho : ∀ a b, u a ⬝ᵥ u b = if a = b then 1 else 0) (a b : J) :
    u b ⬝ᵥ tangent e u V a = coefficient e u V a b := by
  simp [tangent, dotProduct_sum, dotProduct_smul, ho, mul_ite]

omit [DecidableEq I] [DecidableEq J] [Fintype J] in
lemma skew (hV : V.IsHermitian) (a b : J) :
    coefficient e u V a b = -coefficient e u V b a := by
  have he : u b ⬝ᵥ V *ᵥ u a = u a ⬝ᵥ V *ᵥ u b := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hV.isSymm.eq, dotProduct_comm]
  rw [coefficient, coefficient, he, ← div_neg_eq_neg_div, neg_sub]

theorem of_simple {A : Matrix I I ℝ} {x : I → ℝ}
    (hA : A.IsHermitian) (hV : V.IsHermitian) (hs : Injective e)
    (ho : ∀ a b, u a ⬝ᵥ u b = if a = b then 1 else 0)
    (hc : ∀ i j, ∑ a, u a i * u a j = if i = j then 1 else 0)
    (he : ∀ a, (A + diagonal x) *ᵥ u a = e a • u a) :
    Frame A V x (data e u V) := by
  refine ⟨ho, ?_, he, ?_⟩
  · intro a b
    change u a ⬝ᵥ tangent e u V b + tangent e u V a ⬝ᵥ u b = 0
    rw [dotProduct_comm _ (u b), dot_tangent _ _ _ ho, dot_tangent _ _ _ ho,
      skew _ _ _ hV, neg_add_cancel]
  intro a
  change (A + diagonal x) *ᵥ tangent e u V a + V *ᵥ u a =
    e a • tangent e u V a + (u a ⬝ᵥ V *ᵥ u a) • u a
  have h (v w : I → ℝ) (heq : ∀ b, u b ⬝ᵥ v = u b ⬝ᵥ w) : v = w := by
    rw [← reconstruct hc v, ← reconstruct hc w]
    exact sum_congr rfl fun b _ => by rw [heq]
  apply h
  intro b
  rw [dotProduct_add, dotProduct_add, dotProduct_mulVec, ← mulVec_transpose,
    (hA.isSymm.add (isSymm_diagonal _)).eq, he, smul_dotProduct, dotProduct_smul,
    dotProduct_smul, dot_tangent _ _ _ ho, ho, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  by_cases hba : b = a
  · subst b
    simp [coefficient]
  rw [ite_eq_right hba, mul_zero, add_zero, coefficient]
  have hne := sub_ne_zero.mpr (hs.ne (Ne.symm hba))
  field_simp
  ring

/-- The perturbation that changes only the diagonal at site i. -/
def localField (i : I) : Matrix I I ℝ := diagonal (Pi.single i 1)

omit [Fintype I] [DecidableEq J] in
lemma localField_hermitian (i : I) : (localField i).IsHermitian :=
  isHermitian_diagonal _

omit [DecidableEq J] [Fintype J] in
lemma localField_dot (i : I) (a b : J) :
    u b ⬝ᵥ localField i *ᵥ u a = u b i * u a i := by
  rw [localField, diagonal_single, single_mulVec, one_mul]
  simp [dotProduct, update_apply, mul_ite]

end Frame

variable {n : ℕ} {A : Chain n}

namespace Modes

variable (S : Modes A)

def column (a : Fin n) (i : Fin n) := S.u a (site i)

lemma extend_column (a : Fin n) (k : ℕ) : extend (S.column a) k = S.u a k := by
  by_cases h : k = 0 ∨ n < k
  · rw [extend_outside _ _ h, S.outside _ _ h]
  obtain ⟨i, rfl⟩ := exists_site (n := n) (i := k) (by omega) (by omega)
  exact extend_site _ _

lemma column_eigen (a : Fin n) : A.matrix *ᵥ S.column a = S.e a • S.column a := by
  ext i
  rw [A.matrix_mulVec, Pi.smul_apply, smul_eq_mul, S.extend_column, S.extend_column]
  exact (S.eigen a (site i) (site_mem i).1 (site_mem i).2).symm

def data (i : Fin n) := Frame.data S.e S.column (Frame.localField i)

lemma frame {B : Matrix (Fin n) (Fin n) ℝ} {x : Fin n → ℝ} (hB : B.IsHermitian)
    (hA : A.matrix = B + diagonal x) (hs : Injective S.e) (i : Fin n) :
    Frame B (Frame.localField i) x (S.data i) := by
  refine Frame.of_simple _ _ _ hB (Frame.localField_hermitian i) hs S.orthogonal ?_ ?_
  · intro k j
    simpa only [column, site_injective.eq_iff] using
      S.complete (site k) (site j) (site_mem k).1 (site_mem k).2
  · intro a
    rw [← hA, S.column_eigen]

lemma tangent_eq (i a j : Fin n) :
    (S.data i).2.2.2 a j = S.u a (site i) * S.reduced a (site i) (site j) := by
  simp only [data, Frame.data, Frame.tangent, Frame.coefficient, Frame.localField_dot,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, column]
  rw [← add_sum_erase _ _ (mem_univ a)]
  simp only [sub_self, div_zero, zero_mul, zero_add, reduced, mul_sum]
  exact sum_congr rfl fun b _ => by ring

variable (d : Fin n → ℝ)

lemma rate_eq (i : Fin n) : Frame.rate d (S.data i) = S.gradient d (site i) := by
  simp only [Frame.rate, data, Frame.data, Frame.localField_dot, column, gradient, sq]

lemma mass_eq (i j : Fin n) : Frame.mass d j (S.data i) = S.gradient d (site j) := rfl

lemma mixed_eq (i j : Fin n) : Frame.mixed d j (S.data i) = S.hessian d (site i) (site j) := by
  unfold Frame.mixed hessian
  refine sum_congr rfl fun a _ => ?_
  rw [S.tangent_eq]
  change d a * (2 * S.u a (site j) * _) = _
  ring

end Modes

end Mbl.Jacobi
