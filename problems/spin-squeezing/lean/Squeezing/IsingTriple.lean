module

public import Squeezing.IsingWalsh

@[expose] public section

/-!
# A cubic test with all repeated sites removed
-/

noncomputable section
namespace Squeezing.Ising
open ChainOperators Exchange Mixed ThermalQuench
open scoped InnerProductSpace
variable {N : ℕ} {S T : Finset (Fin N)} {i j k : Fin N}
  {p r q s t m u v w a b x y z : ℝ}


abbrev Three (N : ℕ) := Fin N × Fin N × Fin N

def sites (t : Three N) : Finset (Fin N) := {t.1,t.2.1,t.2.2}

abbrev different (t : Three N) : Prop :=
  t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2

def triples (N : ℕ) := (Finset.univ : Finset (Three N)).filter different

theorem mem_triples {t : Three N} : t ∈ triples N ↔ different t := by
  simp [triples]

theorem different_card {t : Three N} (h : different t) : (sites t).card = 3 := by
  obtain ⟨hi,hj,hk⟩ := h
  simp [sites,hi,hj,hk]

theorem multiplicity (S : Finset (Fin N)) :
    ((triples N).filter (fun t => sites t = S)).card ≤ 6 := by
  let U := (triples N).filter (fun t => sites t = S)
  change U.card ≤ 6
  rcases U.eq_empty_or_nonempty with h|⟨⟨a,b,c⟩,h⟩
  · simp [h]
  have he : ({a,b,c} : Finset (Fin N)) = S := (Finset.mem_filter.mp h).2
  let L : Finset (Three N) :=
    {(a,b,c),(a,c,b),(b,a,c),(b,c,a),(c,a,b),(c,b,a)}
  have hs : U ⊆ L := by
    rintro ⟨i,j,k⟩ ht
    obtain ⟨ht,hg⟩ := Finset.mem_filter.mp ht
    obtain ⟨hij,hik,hjk⟩ := mem_triples.mp ht
    have hi : i ∈ ({a,b,c}:Finset (Fin N)) := by rw [he,←hg]; simp [sites]
    have hj : j ∈ ({a,b,c}:Finset (Fin N)) := by rw [he,←hg]; simp [sites]
    have hk : k ∈ ({a,b,c}:Finset (Fin N)) := by rw [he,←hg]; simp [sites]
    change i ≠ j at hij
    change i ≠ k at hik
    change j ≠ k at hjk
    simp only [L,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq] at hi hj hk ⊢
    grind
  refine (Finset.card_le_card hs).trans ?_
  unfold L
  iterate 5
    refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
  simp

theorem triple_bound (f : Config N → ℝ) :
    ∑ t ∈ triples N, coeff (sites t) f ^ 2 ≤ 6*normSq f := by
  rw [←Finset.sum_fiberwise (triples N) sites (fun t => coeff (sites t) f ^ 2)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (full_bound f) (by norm_num : (0:ℝ) ≤ 6))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ => ?_
  refine le_trans (Finset.sum_congr rfl (g:=fun _ => coeff S f ^ 2) fun t ht =>
    by rw [(Finset.mem_filter.mp ht).2]).le ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast multiplicity S) (sq_nonneg _)

def triple (p : Fin N → ℝ) (t : Three N) := p t.1*p t.2.1*p t.2.2

theorem triple_product {t : Three N} (h : different t) (p : Fin N → ℝ) :
    ∏ i ∈ sites t, p i = triple p t := by
  obtain ⟨hi,hj,hk⟩ := h
  simp [sites,hi,hj,hk,triple,mul_assoc]

theorem sum_triple (p : Fin N → ℝ) :
    ∑ t : Three N, triple p t = (∑ i, p i)^3 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,triple,←Finset.mul_sum,←Finset.sum_mul]
  ring

theorem triple_norm (p : Fin N → ℝ) :
    ∑ t ∈ triples N, triple p t ^ 2 ≤ (∑ i, p i ^ 2)^3 := by
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun _ _ _ => sq_nonneg _)) ?_
  rw [←sum_triple (fun i => p i^2)]
  exact (Finset.sum_congr rfl fun _ _ => by simp [triple,mul_pow]).le

theorem off_diagonal (p : Fin N → ℝ) :
    ∑ t ∈ triples N, triple p t =
      (∑ i, p i)^3 - 3*(∑ i, p i)*(∑ i, p i^2) + 2*∑ i, p i^3 := by
  have he (a b c : Fin N) :
      (if different (a,b,c) then triple p (a,b,c) else 0) =
        p a*p b*p c - (if b=a then p a^2*p c else 0) -
        (if c=a then p a^2*p b else 0) - (if c=b then p a*p b^2 else 0) +
        (if c=b then if b=a then 2*p a^3 else 0 else 0) := by
    by_cases hab : b=a
    · subst b
      by_cases h : c=a
      · subst c; simp [different]; ring
      simp [different,h]; ring
    by_cases hac : c=a
    · subst c
      simp [different,hab,Ne.symm hab]; ring
    by_cases hbc : c=b
    · subst c
      simp [different,hab]; ring
    simp [different,hab,hac,hbc,Ne.symm hab,Ne.symm hac,Ne.symm hbc,triple]
  rw [triples,Finset.sum_filter,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,he,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,←Finset.mul_sum]
  simp only [Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true,
    ←Finset.sum_mul,←Finset.mul_sum]
  ring

end Squeezing.Ising
