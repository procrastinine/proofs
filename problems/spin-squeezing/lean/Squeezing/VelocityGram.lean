module

public import Squeezing.HybridGibbs
public import Squeezing.WardThird

@[expose] public section

/-!
# A finite Hilbert–Schmidt inequality for energy transport

Let vⱼ be the columns of an operator T in the energy basis, and aⱼ
the square roots of the Gibbs weights. The mixed overlap with matrix
elements of T is controlled by the fourth moment of its absolute value.
There are no positivity or commutation restrictions on T.
-/

noncomputable section
namespace Squeezing.Velocity
open GuardHilbert TowerIdentity ChainOperators Ward
open scoped InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {ι : Type*} [Fintype ι]

def column (a : ι → ℝ) (v : ι → V) (y : V) : V :=
  ∑ j, ((a j:ℂ)*inner ℂ (v j) y) • v j

theorem diagonal_column (a : ι → ℝ) (v : ι → V) (y : V) :
    (inner ℂ y (column a v y)).re = ∑ j, a j*‖inner ℂ y (v j)‖^2 := by
  rw [column,inner_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_smul_right,mul_assoc,←inner_conj_symm (𝕜:=ℂ) y (v j),Complex.norm_conj,Complex.mul_conj,Complex.re_ofReal_mul,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

theorem square_column (a : ι → ℝ) (v : ι → V) (y : V) :
    ‖column a v y‖^2 = ∑ j, ∑ k, a j*a k*
      (inner ℂ (v k) y * inner ℂ y (v j) * inner ℂ (v j) (v k)).re := by
  rw [←norm_square,column,sum_inner,Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [inner_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_smul_left,inner_smul_right,map_mul,Complex.conj_ofReal,inner_conj_symm,
    ←Complex.re_ofReal_mul,Complex.ofReal_mul]
  congr 1
  ring

theorem column_total (b : OrthonormalBasis ι ℂ V) (a : ι → ℝ) (v : ι → V) :
    (∑ i, ‖column a v (b i)‖^2) =
      ∑ j, ∑ k, a j*a k*‖inner ℂ (v j) (v k)‖^2 := by
  simp only [square_column]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [←Finset.mul_sum,←Complex.re_sum,←Finset.sum_mul,b.sum_inner_mul_inner,
    ←inner_conj_symm (𝕜:=ℂ) (v j) (v k),Complex.norm_conj,
    Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem column_bound (b : OrthonormalBasis ι ℂ V) (a : ι → ℝ) (v : ι → V) :
    (∑ i, ‖column a v (b i)‖^2) ≤ ∑ j, (a j)^2 * ∑ k, ‖inner ℂ (v j) (v k)‖^2 := by
  rw [column_total]
  have hsym : (∑ j, ∑ k, (a k)^2*‖inner ℂ (v j) (v k)‖^2) =
      ∑ j, (a j)^2*∑ k, ‖inner ℂ (v j) (v k)‖^2 := by
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [norm_inner_symm]
  have h (j k) : 2*(a j*a k*‖inner ℂ (v j) (v k)‖^2) ≤
      (a j)^2*‖inner ℂ (v j) (v k)‖^2 + (a k)^2*‖inner ℂ (v j) (v k)‖^2 := by
    linarith only [mul_nonneg (sq_nonneg (a j-a k)) (sq_nonneg ‖inner ℂ (v j) (v k)‖)]
  have ht := Finset.sum_le_sum (s:=Finset.univ) (fun j _ =>
    Finset.sum_le_sum (s:=Finset.univ) (fun k _ => h j k))
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at ht
  rw [hsym] at ht
  linarith only [ht]

theorem gram (b : OrthonormalBasis ι ℂ V) (a : ι → ℝ) (v : ι → V)
    (ha : ∑ i, (a i)^2=1) :
    (∑ i, ∑ j, a i*a j*‖inner ℂ (b i) (v j)‖^2)^2 ≤
      ∑ j, (a j)^2 * ∑ k, ‖inner ℂ (v j) (v k)‖^2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a
    (fun i => (inner ℂ (b i) (column a v (b i))).re)
  rw [ha,one_mul] at h
  have hu (i) : (inner ℂ (b i) (column a v (b i))).re^2 ≤ ‖column a v (b i)‖^2 := by
    rw [←sq_abs]
    have ht := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm (b i) (column a v (b i)))
    rw [b.norm_eq_one,one_mul] at ht
    exact pow_le_pow_left₀ (abs_nonneg _) ht 2
  have ht := (h.trans (Finset.sum_le_sum fun i _ => hu i)).trans (column_bound b a v)
  simp only [diagonal_column,Finset.mul_sum,mul_assoc] at ht ⊢
  exact ht

end Squeezing.Velocity
