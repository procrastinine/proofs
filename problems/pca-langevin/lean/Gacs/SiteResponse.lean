import Gacs.Footprints

/-!
# From products of individual spin responses to a positive sum

On one branch of a circuit expansion each spin contributes a real
scalar. We normalize it by the scalar with every operation ideal.
Changing a read on one spin changes only that spin's response.
-/

open Finset Real

noncomputable section

namespace Gacs.LocalWeights

variable {ι X : Type*} [DecidableEq ι] [DecidableEq X]
  {P : Footprints ι X} {a : ι → ℝ}

/-- The coefficient of a branch is a product of the signed strengths `a i`.
A disturbance meeting one spin can change its normalized response by
at most a fixed factor `M` in absolute value. -/
structure Response (P : Footprints ι X) (a : ι → ℝ) where
  q : X → Finset ι → ℝ
  M : ℝ
  unit : ∀ x, q x ∅ = 1
  ignore : ∀ x A B, (∀ i ∈ B, x ∉ P.F i) → q x (A ∪ B) = q x A
  one : 1 ≤ M
  cost_one : ∀ x A, |q x A| ≤ ∏ i ∈ A, if x ∈ P.F i then M else 1
  cost : ∀ i, |a i| * M ^ (P.F i).card ≤ P.b i

namespace Response

variable (u : Response P a)

theorem absent (x : X) (A : Finset ι) (h : ∀ i ∈ A, x ∉ P.F i) :
    u.q x A = 1 := by
  simpa [u.unit] using u.ignore x ∅ A h

theorem separate (x : X) (A B : Finset ι)
    (h : ∀ i ∈ A, ∀ j ∈ B, ¬P.control.touch i j) :
    u.q x (A ∪ B) = u.q x A * u.q x B := by
  by_cases ht : ∃ i ∈ A, x ∈ P.F i
  · obtain ⟨i,hi,hx⟩ := ht
    have hb : ∀ j ∈ B, x ∉ P.F j := fun j hj hy => h i hi j hj ⟨x,hx,hy⟩
    rw [u.ignore _ _ _ hb, u.absent _ _ hb, mul_one]
  · have ha : ∀ i ∈ A, x ∉ P.F i := fun i hi hx => ht ⟨i,hi,hx⟩
    rw [union_comm, u.ignore _ _ _ ha, u.absent _ _ ha, one_mul]

/-- Sufficient condition when one uniform bound works no matter
how many disturbances reach a spin. -/
theorem uniform {M q : ℝ} (one : 1 ≤ M) (x : X) (A : Finset ι)
    (bound : |q| ≤ M) (absent : (∀ i ∈ A, x ∉ P.F i) → q = 1) :
    |q| ≤ ∏ i ∈ A, if x ∈ P.F i then M else 1 := by
  have hc (i : ι) : 1 ≤ if x ∈ P.F i then M else 1 := by
    split <;> simp [one]
  by_cases ht : ∃ i ∈ A, x ∈ P.F i
  · obtain ⟨i,hi,hx⟩ := ht
    refine bound.trans ?_
    rw [← insert_erase hi, prod_insert (notMem_erase i A), ite_eq_left hx]
    exact le_mul_of_one_le_right (le_trans zero_le_one one)
      (one_le_prod₀ fun j _ => hc j)
  · rw [absent (fun i hi hx => ht ⟨i,hi,hx⟩), abs_one]
    exact one_le_prod₀ fun i _ => hc i

variable [Fintype X]

def weight (A : Finset ι) := (∏ i ∈ A, a i) * ∏ x, u.q x A

theorem bounded_weight (A : Finset ι) : |u.weight A| ≤ ∏ i ∈ A, P.b i := by
  rw [weight, abs_mul, abs_prod, abs_prod]
  calc
    _ ≤ (∏ i ∈ A, |a i|) * ∏ x, ∏ i ∈ A, if x ∈ P.F i then u.M else 1 :=
      mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun x _ => abs_nonneg _)
        (fun x _ => u.cost_one x A)) (prod_nonneg fun _ _ => abs_nonneg _)
    _ = ∏ i ∈ A, (|a i| * u.M ^ (P.F i).card) := by
      rw [prod_comm, prod_mul_distrib]
      congr 1
      exact prod_congr rfl fun i _ => by
        rw [prod_ite_mem univ (P.F i) (fun _ => u.M)]
        simp
    _ ≤ _ := prod_le_prod₀ (fun i _ => mul_nonneg (abs_nonneg _)
      (pow_nonneg (le_trans zero_le_one u.one) _)) (fun i _ => u.cost i)

theorem admissible : P.control.Admissible u.weight where
  unit := by simp [weight, u.unit]
  bound := u.bounded_weight
  separate A B hd ht := by
    have hq : ∏ x, u.q x (A ∪ B) = (∏ x, u.q x A) * ∏ x, u.q x B := by
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun x _ => u.separate x A B ht
    simp only [weight, prod_union hd, hq]
    ring

theorem positive (L : Finset ι) : 0 < Z u.weight L := Control.positive u.admissible L

theorem one_change (v : Response P a) {x : X}
    (he : ∀ y, y ≠ x → u.q y = v.q y) (L : Finset ι) :
    Z u.weight L ≤ exp (4 * P.δ) * Z v.weight L := by
  apply Footprints.compare u.admissible v.admissible (x := x) _ L
  intro A hA
  rw [weight, weight]
  congr 1
  refine prod_congr rfl ?_
  intro y _
  by_cases hy : y = x
  · rw [hy, u.absent x A hA, v.absent x A hA]
  · rw [he y hy]

end Response
end Gacs.LocalWeights
