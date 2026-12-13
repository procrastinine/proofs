module

public import Quench.Three.Slit.Sides

/-!
# The weighted boundary identity for the three-state square

Each corner receives contributions from the two incident sides. With
the resulting coefficient at every boundary vertex, the weighted sum
of free connection probabilities from the origin is exactly the square
root of three. In particular the ordinary sum is bounded below by the
same constant at every radius.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.Potts.Three.Slit

open FK

def radius (p : ℤ × ℤ) := max (max p.1 (-p.1)) (max p.2 (-p.2))
def shell (n : ℤ) := (I n ×ˢ I n).filter fun p => radius p = n

def coefficient (n : ℤ) (p : ℤ × ℤ) : ℝ :=
  (if p.2 = n then b-a else 0) + (if p.2 = -n then b-a else 0) +
    (if p.1 = -n then 2*a else 0) + (if p.1 = n then a else 0)

variable {n : ℤ} {p : ℤ × ℤ}

theorem shell_mem : p ∈ shell n ↔ p.1 ∈ I n ∧ p.2 ∈ I n ∧ radius p = n := by
  rw [shell,mem_filter,mem_product,and_assoc]

theorem on_shell (hp : p ∈ shell n) : p.1 = n ∨ p.1 = -n ∨ p.2 = n ∨ p.2 = -n := by
  rw [shell_mem,radius] at hp
  omega

theorem coefficient_mem (hn : 0 < n) (hp : p ∈ shell n) :
    coefficient n p ∈ Set.Ioc (0:ℝ) 1 := by
  have h := on_shell hp
  rw [Set.mem_Ioc, coefficient, a,b]
  split_ifs <;> first | omega | constructor <;> linarith [R_bounds.1,R_bounds.2]

theorem coefficient_zero (hp : p ∈ I n ×ˢ I n) (he : radius p ≠ n) :
    coefficient n p = 0 := by
  simp only [mem_product,mem_I] at hp
  unfold radius at he
  unfold coefficient
  split_ifs <;> first | omega | ring

theorem row_sum {y : ℤ} (hy : y ∈ I n) (c : ℝ) (f : ℤ → ℤ → ℝ) :
    (∑ p ∈ I n ×ˢ I n, (if p.2 = y then c else 0) * f p.1 p.2) = c * ∑ i ∈ I n, f i y := by
  rw [sum_product]
  simp [ite_mul,hy,mul_sum]

theorem column_sum {x : ℤ} (hx : x ∈ I n) (c : ℝ) (f : ℤ → ℤ → ℝ) :
    (∑ p ∈ I n ×ˢ I n, (if p.1 = x then c else 0) * f p.1 p.2) = c * ∑ j ∈ I n, f x j := by
  rw [sum_product,sum_comm]
  simp [ite_mul,hx,mul_sum]

namespace Chart

variable {V : Type*} [Fintype V] [DecidableEq V] {G : Grid V} (S : Chart G n)

theorem weighted :
    (∑ p ∈ shell n, coefficient n p * S.prob p.1 p.2) = R := by
  rw [shell, sum_subset (filter_subset _ _ : shell n ⊆ I n ×ˢ I n) ?_]
  · unfold coefficient
    simp only [add_mul,sum_add_distrib]
    rw [row_sum S.upper,row_sum S.lower,column_sum S.lower,column_sum S.upper,← mul_add]
    exact S.weighted_sides
  intro p hp he
  have h : radius p ≠ n := fun h => he (mem_filter.mpr ⟨hp,h⟩)
  rw [coefficient_zero hp h,zero_mul]

theorem boundary : R ≤ ∑ p ∈ shell n, S.prob p.1 p.2 := by
  rw [← S.weighted]
  exact sum_le_sum fun _ hp => mul_le_of_le_one_left (S.prob_mem _ _).1
    (coefficient_mem S.pos hp).2

end Chart

end Quench.Potts.Three.Slit
