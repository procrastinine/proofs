module

public import Squeezing.SpectrumLocal

@[expose] public section

/-!
# Sums of two-site products and of commutators
-/

noncomputable section
namespace Squeezing.Ward
open Filter
open scoped Topology

open TowerIdentity ChainOperators

variable {N k l : ℕ} {A B H : Op N} {J K T U C R : ℝ}

variable {ι ν : Type} [Fintype ι] [Fintype ν] {X : ι → Op N} {Y : ν → Op N}
  {S : ι → Finset (Fin N)} {P : ν → Finset (Fin N)}

theorem OnSite.pairs (Z : ι → ν → Op N) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : OnSite S (fun i => ‖X i‖) J) (hp : OnSite P (fun j => ‖Y j‖) K)
    (hr : ∀ i, (∑ j, ‖Z i j‖) ≤ a*‖X i‖)
    (hc : ∀ j, (∑ i, ‖Z i j‖) ≤ b*‖Y j‖) :
    OnSite (fun z : ι × ν => S z.1 ∪ P z.2) (fun z => ‖Z z.1 z.2‖) (a*J+b*K) := by
  intro x
  rw [Fintype.sum_prod_type]
  have he (i : ι) (j : ν) :
      (if x ∈ S i ∪ P j then ‖Z i j‖ else 0) ≤
      (if x ∈ S i then ‖Z i j‖ else 0)+(if x ∈ P j then ‖Z i j‖ else 0) := by
    by_cases hi : x ∈ S i <;> by_cases hj : x ∈ P j <;> simp [hi,hj]
  apply (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => he i j).trans
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f:=fun i j => if x ∈ P j then ‖Z i j‖ else 0)]
  apply add_le_add
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (hs x) ha)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : x ∈ S i
    · simpa [h] using hr i
    · simp [h]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hp x) hb)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : x ∈ P j
  · simpa [h] using hc j
  · simp [h]

theorem Expansion.pairs (Z : ι → ν → Op N) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hJ : 0 ≤ J) (hK : 0 ≤ K)
    (hs : OnSite S (fun i => ‖X i‖) J) (hp : OnSite P (fun j => ‖Y j‖) K)
    (hu : (∑ j, ‖Y j‖) ≤ U)
    (hk : ∀ i, (S i).card ≤ k) (hl : ∀ j, (P j).card ≤ l)
    (hne : ∀ i, (S i).Nonempty)
    (hz : ∀ i j, Supported (S i ∪ P j) (Z i j))
    (hr : ∀ i, (∑ j, ‖Z i j‖) ≤ a*‖X i‖)
    (hc : ∀ j, (∑ i, ‖Z i j‖) ≤ b*‖Y j‖) :
    Expansion (∑ i, ∑ j, Z i j) (k+l) (a*J+b*K) (b*U) := by
  rw [←Fintype.sum_prod_type (fun z : ι × ν => Z z.1 z.2)]
  refine Expansion.of_sum (fun z : ι × ν => Z z.1 z.2) (fun z => S z.1 ∪ P z.2)
    (fun z => hz z.1 z.2)
    (fun z => (Finset.card_union_le _ _).trans (Nat.add_le_add (hk z.1) (hl z.2)))
    (fun z => (hne z.1).mono Finset.subset_union_left) (by positivity)
    (OnSite.pairs (X:=X) (Y:=Y) Z ha hb hs hp hr hc) ?_
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  refine (Finset.sum_le_sum fun j _ => hc j).trans ?_
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left hu hb

theorem Expansion.mul (a : Expansion A k J T) (b : Expansion B l K U) :
    Expansion (A*B) (k+l) (U*J+T*K) (T*U) := by
  obtain ⟨ι,hι,X,S,ha,hx,hk,hne,hj,ht⟩ := a.parts
  obtain ⟨ν,hν,Y,P,hb,hy,hl,_,hp,hu⟩ := b.parts
  rw [ha,hb,Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Expansion.pairs (X:=X) (Y:=Y) (fun i j => X i*Y j) b.bound a.bound a.positive b.positive
    hj hp hu hk hl hne
  · exact fun i j => ((hx i).mono Finset.subset_union_left).mul
      ((hy j).mono Finset.subset_union_right)
  · intro i
    apply (Finset.sum_le_sum fun j _ => norm_mul_le (X i) (Y j)).trans
    rw [←Finset.mul_sum,mul_comm]
    exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)
  intro j
  apply (Finset.sum_le_sum fun i _ => norm_mul_le (X i) (Y j)).trans
  rw [←Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)

end Squeezing.Ward
