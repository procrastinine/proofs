module

public import Squeezing.HomogeneousConverse

@[expose] public section

/-!
# Testing integer relations by one matrix determinant

One operator can encode both the energy and the target phase, as its
real and imaginary parts. To ask whether a fixed integer combination of
levels has a given value, take a weighted sum on a tensor product. This
detects relations through crossings, including permanent degeneracies.
-/

noncomputable section
namespace Squeezing.Homogeneous
open Filter ChainOperators
open scoped Topology InnerProductSpace

namespace Relations

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

def tensor (A : ι → Matrix σ σ ℂ) : Matrix (ι → σ) (ι → σ) ℂ :=
  .of fun x y => ∏ i, A i (x i) (y i)

omit [DecidableEq σ] in
theorem tensor_mul (A B : ι → Matrix σ σ ℂ) :
    tensor A * tensor B = tensor (fun i => A i * B i) := by
  ext x y
  simp only [Matrix.mul_apply,tensor,Matrix.of_apply]
  rw [Fintype.prod_sum (κ := fun _ : ι => σ)
    (fun i j => A i (x i) j * B i j (y i))]
  simp only [Finset.prod_mul_distrib]

omit [DecidableEq ι] [Fintype σ] in
theorem tensor_one :
    tensor (fun _ : ι => (1 : Matrix σ σ ℂ)) = 1 := by
  ext x y
  simp only [tensor,Matrix.of_apply,Matrix.one_apply,Fintype.prod_boole,funext_iff]

omit [DecidableEq ι] [Fintype σ] in
theorem tensor_diagonal (f : ι → σ → ℂ) :
    tensor (fun i => Matrix.diagonal (f i)) =
    Matrix.diagonal (fun x => ∏ i, f i (x i)) := by
  ext x y
  simp only [tensor,Matrix.of_apply,Matrix.diagonal_apply,Finset.prod_ite_zero,
    Finset.mem_univ,true_implies,funext_iff]

def single (i : ι) (A : Matrix σ σ ℂ) :=
  tensor (fun j => if i = j then A else 1)

theorem single_intertwine (i : ι) {A B V : Matrix σ σ ℂ} (h : A*V = V*B) :
    single i A * tensor (fun _ : ι => V) = tensor (fun _ : ι => V) * single i B := by
  rw [single,single,tensor_mul,tensor_mul]
  congr 1
  funext j
  by_cases e : i = j <;> simp [e,h]

omit [Fintype σ] in
theorem single_diagonal (i : ι) (f : σ → ℂ) :
    single i (Matrix.diagonal f) = Matrix.diagonal (fun x => f (x i)) := by
  have h : (fun j => if i = j then Matrix.diagonal f else 1) =
      (fun j => Matrix.diagonal (fun a => if i = j then f a else 1)) := by
    funext j
    by_cases e : i = j <;> simp [e]
  rw [single,h,tensor_diagonal]
  simp only [Fintype.prod_ite_eq]

def test (n : ι → ℤ) (z : ℂ) (A : Matrix σ σ ℂ) :=
  (∑ i, (n i:ℂ) • single i A) - z • 1

theorem test_intertwine (n : ι → ℤ) (z : ℂ) {A B V : Matrix σ σ ℂ} (h : A*V = V*B) :
    test n z A * tensor (fun _ : ι => V) = tensor (fun _ : ι => V) * test n z B := by
  simp only [test,sub_mul,mul_sub,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,
    mul_smul_comm,one_mul,mul_one,single_intertwine _ h]

omit [Fintype σ] in
theorem test_diagonal (n : ι → ℤ) (z : ℂ) (f : σ → ℂ) :
    test n z (Matrix.diagonal f) =
      Matrix.diagonal (fun x => (∑ i, (n i:ℂ)*f (x i)) - z) := by
  ext x y
  by_cases h : x = y <;>
    simp [test,Matrix.sum_apply,single_diagonal,h]

/-- An integer relation detected in any basis, with repetitions of levels allowed. -/
theorem test_det (n : ι → ℤ) (z : ℂ) {A V W : Matrix σ σ ℂ} {f : σ → ℂ}
    (hi : W*V = 1) (he : A*V = V*Matrix.diagonal f) :
    (test n z A).det = ∏ x : ι → σ, ((∑ i, (n i:ℂ)*f (x i)) - z) := by
  have h : tensor (fun _ : ι => W) * tensor (fun _ : ι => V) = 1 := by
    rw [tensor_mul]
    simp only [hi,tensor_one]
  have e := congrArg Matrix.det (test_intertwine n z he)
  rw [Matrix.det_mul,Matrix.det_mul,test_diagonal,Matrix.det_diagonal,mul_comm] at e
  exact mul_left_cancel₀ (Matrix.det_ne_zero_of_left_inverse h) e

end Relations

end Squeezing.Homogeneous
