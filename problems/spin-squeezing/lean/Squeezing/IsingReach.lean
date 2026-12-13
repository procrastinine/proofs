module

public import Squeezing.IsingReading

@[expose] public section

/-!
# Restricting the cubic test to the interaction graph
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

def near (i : Fin N) := Finset.univ.filter fun j =>
  i=j ∨ d.K i j ≠ 0 ∨ ∃ k, d.K k i ≠ 0 ∧ d.K k j ≠ 0

def Reach (V : ℝ) : Prop := ∀ i, ((d.near i).card : ℝ) ≤ V

def mass := ∑ i, d.localX i^2
def patch (i : Fin N) := ∑ j ∈ d.near i, d.localX j^2

theorem reaches : d.Reach N := by
  intro i
  have he := Finset.card_le_univ (d.near i)
  rw [Fintype.card_fin] at he
  exact_mod_cast he

theorem near_symm (i j : Fin N) : j ∈ d.near i ↔ i ∈ d.near j := by
  simp only [near,Finset.mem_filter,Finset.mem_univ,true_and]
  rw [d.symm i j]
  exact or_congr eq_comm (or_congr Iff.rfl (exists_congr fun _ => and_comm))

theorem link (h : d.slope i j ≠ 0) : d.K i j ≠ 0 := by
  intro he
  apply h
  rw [d.slope_erase,d.symm j i,he,Real.sin_zero,zero_mul,mul_zero]

theorem neighbor (h : d.slope i j ≠ 0) : j ∈ d.near i :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr (Or.inl (d.link h))⟩

theorem overlap (hi : d.slope k i ≠ 0) (hj : d.slope k j ≠ 0) : j ∈ d.near i :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inr (Or.inr ⟨k,d.link hi,d.link hj⟩)⟩

theorem mass_nn : 0 ≤ d.mass := Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem patch_nn (i) : 0 ≤ d.patch i := Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem patch_le (h : d.Reach V) (i) : d.patch i ≤ V := by
  refine le_trans (Finset.sum_le_sum (s:=d.near i) (g:=fun _ => (1:ℝ)) fun j _ => ?_) ?_
  · simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (d.localX_bound j) 2
  simpa using h i

theorem patch_total (h : d.Reach V) : ∑ i, d.patch i ≤ V*d.mass := by
  have he (i) : d.patch i = ∑ j, if i ∈ d.near j then d.localX j^2 else 0 := by
    rw [patch,←Finset.sum_filter,show Finset.univ.filter (fun j => i ∈ d.near j) = d.near i by
      ext j; simp [d.near_symm i j]]
  simp only [he]
  rw [Finset.sum_comm,mass,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [←Finset.sum_filter,show Finset.univ.filter (· ∈ d.near j) = d.near j by ext; simp,
    Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (h j) (sq_nonneg _)

def test (t : Three N) := if t.2.1 ∈ d.near t.1 ∧ t.2.2 ∈ d.near t.1
  then triple d.localX t else 0

theorem test_response (u v c : ℝ) {t : Three N} (h : different t) :
    d.test t * coeff (sites t) (d.signal u v c) =
      -u * ∑ i, d.localX i * triple (d.slope i) t := by
  rw [test]
  split
  · exact d.signal_cubic u v c h
  next he =>
    rw [zero_mul]
    have ht (i : Fin N) : triple (d.slope i) t = 0 := by
      by_contra h'
      have h₁ : d.slope i t.1 ≠ 0 := by intro h; apply h'; simp [triple,h]
      have h₂ : d.slope i t.2.1 ≠ 0 := by intro h; apply h'; simp [triple,h]
      have h₃ : d.slope i t.2.2 ≠ 0 := by intro h; apply h'; simp [triple,h]
      exact he ⟨d.overlap h₁ h₂,d.overlap h₁ h₃⟩
    simp [ht]

theorem test_full : ∑ t ∈ triples N, d.test t^2 ≤ d.mass^3 := by
  refine le_trans ?_ (triple_norm d.localX)
  apply Finset.sum_le_sum
  intro t _
  rw [test]
  split
  · exact le_rfl
  rw [zero_pow (by decide : 2 ≠ 0)]
  exact sq_nonneg _

theorem test_le (h : d.Reach V) : ∑ t ∈ triples N, d.test t^2 ≤ V^2*d.mass := by
  have he (i : Fin N) :
      (∑ t : Fin N × Fin N, d.test (i,t)^2) = d.localX i^2 * (d.patch i * d.patch i) := by
    let f (j : Fin N) := if j ∈ d.near i then d.localX j^2 else 0
    have ht (j k : Fin N) : d.test (i,j,k)^2 = d.localX i^2 * (f j * f k) := by
      simp only [test,triple,f]
      by_cases hj : j ∈ d.near i <;> by_cases hk : k ∈ d.near i <;>
        simp [hj,hk,mul_pow,mul_assoc]
    have hs : (∑ j, f j) = d.patch i := by
      unfold f patch
      rw [←Finset.sum_filter,show Finset.univ.filter (· ∈ d.near i) = d.near i by ext; simp]
    simp only [Fintype.sum_prod_type,ht,←Finset.mul_sum,←Finset.sum_mul,hs]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => sq_nonneg _)).trans ?_
  rw [Fintype.sum_prod_type,mass,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [he,mul_comm,←sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (d.patch_nn i) (d.patch_le h i) 2)
    (sq_nonneg _)

end Angles

end Squeezing.Ising
