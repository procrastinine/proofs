import Gacs.RankNorm

/-!
# The normalized two-region correlation matrix

The first array is divided by the square root of a left marginal
eigenvalue and the second by a right one. Orthonormal rows on each
side suffice for the matrix obtained by regrouping indices to be a
contraction. The two arrays need not be equal.
-/

noncomputable section
namespace Gacs.Correlation
open Matrix Finset
open scoped ComplexConjugate

variable {I J E : Type*} [Fintype I] [Fintype J] [Fintype E]
  [DecidableEq I] [DecidableEq J]

def OrthogonalRows (u : I → J → ℂ) :=
  ∀ i k, ∑ j, u i j * conj (u k j) = if i = k then 1 else 0

omit [DecidableEq I] in
theorem expand (x v : I → ℂ) :
    (↑(‖∑ i, x i * v i‖^2) : ℂ) =
      ∑ i, ∑ k, x i * conj (x k) * (v i * conj (v k)) := by
  rw [Complex.sq_norm,← Complex.mul_conj,map_sum,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [map_mul]
  ring

omit [DecidableEq J] in
theorem OrthogonalRows.linear {u : I → J → ℂ} (h : OrthogonalRows u) (x : I → ℂ) :
    ∑ j, ‖∑ i, x i * u i j‖^2 = sq x := by
  apply Complex.ofReal_injective
  unfold sq
  rw [Complex.ofReal_sum,Complex.ofReal_sum]
  simp_rw [expand x]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp_rw [← mul_sum,h i]
  simp [mul_ite,Complex.mul_conj,Complex.sq_norm]

def link (u : I → J × E → ℂ) (v : J → I × E → ℂ) : Matrix (I × I) (J × J) ℂ :=
  Matrix.of fun a b => ∑ e, u a.1 (b.1,e) * v b.2 (a.2,e)

def left (u : I → J × E → ℂ) (x : I × I → ℂ) (t : I × J × E) :=
  ∑ i, x (i,t.1) * u i t.2

def right (v : J → I × E → ℂ) (y : J × J → ℂ) (t : I × J × E) :=
  ∑ l, y (t.2.1,l) * v l (t.1,t.2.2)

omit [DecidableEq I] [DecidableEq J] in
theorem contract_indices (u : I → J × E → ℂ) (v : J → I × E → ℂ)
    (x : I × I → ℂ) (y : J × J → ℂ) :
    x ⬝ᵥ (link u v) *ᵥ y = ∑ t, left u x t * right v y t := by
  simp only [dotProduct,Matrix.mulVec,link,Matrix.of_apply,Fintype.sum_prod_type,left,right,
    sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [DecidableEq J] in
theorem left_norm {u : I → J × E → ℂ} (h : OrthogonalRows u) (x : I × I → ℂ) :
    sq (left u x) = sq x := by
  unfold sq
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type (f := fun i : I × I => ‖x i‖^2),
      sum_comm (f := fun i k => ‖x (i,k)‖^2)]
  exact sum_congr rfl fun k _ => h.linear (fun i => x (i,k))

omit [DecidableEq I] in
theorem right_norm {v : J → I × E → ℂ} (h : OrthogonalRows v) (y : J × J → ℂ) :
    sq (right v y) = sq y := by
  unfold sq
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type (f := fun j : J × J => ‖y j‖^2)]
  simp_rw [Fintype.sum_prod_type]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have he := h.linear (fun l => y (j,l))
  rw [Fintype.sum_prod_type] at he
  exact he

theorem link_rank {u : I → J × E → ℂ} {v : J → I × E → ℂ}
    (hu : OrthogonalRows u) (hv : OrthogonalRows v) :
    hs (link u v) ≤ (link u v).rank := by
  apply bilinear
  intro x y
  rw [contract_indices]
  have hh := cauchy (left u x) (right v y)
  rw [left_norm hu,right_norm hv] at hh
  exact hh

end Gacs.Correlation
