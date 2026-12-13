module

public import Squeezing.IsingReach

@[expose] public section

/-!
# Contraction of the spin response against cubic sign products
-/

noncomputable section
namespace Squeezing.Ising
open ChainOperators Exchange Mixed ThermalQuench
open scoped InnerProductSpace
variable {N : ℕ} {S T : Finset (Fin N)} {i j k : Fin N}
  {p r q s t m u v w a b x y z : ℝ}

namespace Angles
variable (d : Angles N)
variable {V B C D E F L M W A R h c : ℝ}

def D₂ (i : Fin N) := ∑ j, d.slope i j^2
def D₃ (i : Fin N) := ∑ j, d.slope i j^3

def cubicSum := ∑ i, d.localX i *
    (d.totalSlope i^3 - 3*d.totalSlope i*d.D₂ i + 2*d.D₃ i)

theorem projection (u v c : ℝ) :
    ∑ t ∈ triples N, d.test t * coeff (sites t) (d.signal u v c) = -u*d.cubicSum := by
  rw [Finset.sum_congr rfl (fun t ht => d.test_response u v c (mem_triples.mp ht)),
    ←Finset.mul_sum,Finset.sum_comm]
  simp only [←Finset.mul_sum,off_diagonal,cubicSum,totalSlope,D₂,D₃]

theorem cubic_power (h : d.Reach V) (u v c : ℝ) :
    (-u*d.cubicSum)^2 ≤ V^2*d.mass * (6*normSq (d.signal u v c)) := by
  rw [←d.projection u v c]
  have hb := triple_bound (d.signal u v c)
  refine le_trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _) ?_
  exact mul_le_mul (d.test_le h) hb (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (mul_nonneg (sq_nonneg _) d.mass_nn)

theorem cubic_full (u v c : ℝ) :
    (-u*d.cubicSum)^2 ≤ d.mass^2*d.mass * (6*normSq (d.signal u v c)) := by
  rw [←d.projection u v c,←pow_succ]
  refine le_trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _) ?_
  exact mul_le_mul d.test_full (triple_bound _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (pow_nonneg d.mass_nn _)

theorem local_pair (i : Fin N) (f : Fin N → ℝ) (hf : ∀ j, |f j| ≤ 1) :
    (d.localX i * ∑ j, d.slope i j * f j)^2 ≤ d.patch i := by
  have he : d.localX i * (∑ j, d.slope i j * f j) =
      ∑ j ∈ d.near i, d.localX j * (d.slope j i * f j) := by
    rw [Finset.mul_sum]
    refine Eq.trans (Finset.sum_subset (Finset.subset_univ (d.near i)) ?_).symm ?_
    · intro j _ hj
      have hz : d.slope i j = 0 := by_contra fun ht => hj (d.neighbor ht)
      rw [hz,zero_mul,mul_zero]
    exact Finset.sum_congr rfl fun j _ => by rw [←mul_assoc,d.symmetry,mul_assoc]
  rw [he]
  have hk : ∑ j ∈ d.near i, (d.slope j i * f j)^2 ≤ 1 := by
    have hl : ∑ j ∈ d.near i, d.slope j i ^ 2 ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)).trans
        ((d.column i).trans (sub_le_self _ (sq_nonneg _)))
    refine le_trans (Finset.sum_le_sum fun j _ => ?_) hl
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (by
      simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hf j) 2)
  exact (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_of_le_one_right (d.patch_nn i) hk)

theorem local_slope (i : Fin N) : (d.localX i * d.totalSlope i)^2 ≤ d.patch i := by
  simpa only [totalSlope,mul_one] using d.local_pair i (fun _ => 1) (by simp)

theorem local_D (i : Fin N) : (d.localX i * d.D₂ i)^2 ≤ d.patch i := by
  simpa only [D₂,←sq] using d.local_pair i (d.slope i) (d.slope_bound i)

theorem D_abs (i : Fin N) : |d.D₃ i| ≤ d.D₂ i := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  rw [pow_succ,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_right (sq_nonneg _) (d.slope_bound _ _)

theorem D_sum (h : d.Reach V) :
    ∑ i, (d.localX i * d.D₂ i)^2 ≤ V*d.mass :=
  (Finset.sum_le_sum fun i _ => d.local_D i).trans (d.patch_total h)

end Angles

end Squeezing.Ising
