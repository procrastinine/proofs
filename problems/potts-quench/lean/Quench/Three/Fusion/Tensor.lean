module

public import Quench.Three.Fusion.Plane

/-!
# The intermediate colour of a product of two inversion remainders

The state on the joining row ranges over all colour configurations.
Expanding an ordered product of independent sums permits us to contract
the intermediate colour at each site in the tensor of two auxiliary
planes.
-/

@[expose] public section
noncomputable section

open Finset Matrix
namespace Quench.Potts

variable {n : ℕ}

/-- Ordered distributivity, with no commutativity assumption on the factors. -/
theorem ringProduct_sum {A E : Type*} [Semiring A] [Fintype E]
    (M : Fin n → E → A) :
    ringProduct (fun i => ∑ e, M i e) = ∑ f : Fin n → E, ringProduct (fun i => M i (f i)) := by
  induction n with
  | zero => simp [ringProduct]
  | succ n ih =>
    rw [ringProduct_succ, ih (fun i => M i.succ), sum_mul,
      ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => E)), Fintype.sum_prod_type]
    refine sum_congr rfl fun e _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun f _ => ?_
    rw [ringProduct_succ]
    simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]

namespace Three

variable {K : Type*} [Field K] [CharZero K]

/-- Tensor product, in the same ordering as the fusion intertwiner. -/
def tensor (A B : Matrix Plane Plane K) : Matrix Pair Pair K :=
  Matrix.of fun i j => A (fst i) (fst j) * B (snd i) (snd j)

omit [CharZero K] in
theorem tensor_one : tensor (1 : Matrix Plane Plane K) 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [tensor, fst, snd, Matrix.one_apply]

omit [CharZero K] in
theorem tensor_mul (A B C D : Matrix Plane Plane K) :
    tensor (A * C) (B * D) = tensor A B * tensor C D := by
  ext i j
  simp only [tensor, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_four]
  norm_num [fst, snd]
  ring

omit [CharZero K] in
theorem tensor_trace (A B : Matrix Plane Plane K) :
    (tensor A B).trace = A.trace * B.trace := by
  norm_num [tensor, Matrix.trace, Fin.sum_univ_two, Fin.sum_univ_four, fst, snd,
    Matrix.diag_apply]
  ring

omit [CharZero K] in
theorem tensor_product (A B : Fin n → Matrix Plane Plane K) :
    ringProduct (fun i => tensor (A i) (B i)) = tensor (ringProduct A) (ringProduct B) := by
  induction n with
  | zero => simp [ringProduct, tensor_one]
  | succ n ih =>
    rw [ringProduct_succ, ih, ringProduct_succ A, ringProduct_succ B, tensor_mul]

/-- At a single site, sum the product over its intermediate colour. -/
def joined (u r v s : K) (a b : Colour) : Matrix Pair Pair K :=
  ∑ c, tensor (block u r a c) (block v s c b)

theorem joined_trace (hn : 0 < n) {u r v s : K}
    (h : u + r = -3 * u * r) (h' : v + s = -3 * v * s) (a b : Fin n → Colour) :
    (remainder Colour n u r * remainder Colour n v s) a b =
      (ringProduct fun i => joined u r v s (a i) (b i)).trace := by
  rw [Matrix.mul_apply]
  unfold joined
  rw [ringProduct_sum, trace_sum]
  refine sum_congr rfl fun c _ => ?_
  rw [block_trace hn h, block_trace hn h', tensor_product, tensor_trace]

end Three

end Quench.Potts
end
