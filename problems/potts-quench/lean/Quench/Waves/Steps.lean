module

public import Quench.Waves.Factors

/-!
# Moving one labelled arrow and interchanging two neighbours
-/

@[expose] public section
noncomputable section

open Finset Matrix Filter Topology
namespace Quench.Bethe

open Four
open scoped Classical

variable {n : ℕ}
namespace Packet

variable {D : Packet n} {d t : ℂ}


variable {x y : Fin n → ℕ} {i j : Fin n}

private theorem step_product {z : ℂ} (D : Packet n) (i : Fin n)
    (hi : D.a i ^ y i = D.a i ^ x i * z) (hy : ∀ k, k ≠ i → y k = x k) :
    (∏ k, D.a k ^ y k) = (∏ k, D.a k ^ x k) * z := by
  calc
    _ = ∏ k, (D.a k ^ x k * if k=i then z else 1) := by
      refine prod_congr rfl fun k _ => ?_
      by_cases h : k=i
      · simpa [h] using hi
      simp [h,hy k h]
    _ = _ := by rw [prod_mul_distrib]; simp

theorem step (D : Packet n) (i : Fin n)
    (hi : y i = x i + 1) (ho : ∀ k, k ≠ i → y k = x k)
    (hx : Function.Injective x) (hy : Function.Injective y) :
    D.term y = D.term x * D.a i := by
  have he (p q : Fin n) : y p < y q ↔ x p < x q := by
    by_cases hp : p=i
    · by_cases hq : q=i
      · simp [hp,hq]
      have hh := hy.ne hq
      rw [hp,ho q hq,hi]
      rw [ho q hq,hi] at hh
      omega
    by_cases hq : q=i
    · have hh := hx.ne hp
      rw [hq,ho p hp,hi]
      omega
    rw [ho p hp,ho q hq]
  have ha : D.a i ^ y i = D.a i ^ x i * D.a i := by rw [hi,pow_succ]
  simp only [term,factors,he,step_product D i ha ho,mul_assoc]

theorem Law.wrap (h : D.Law d t) (i : Fin n)
    (hi : x i = 0) (he : y i = 2*n) (ho : ∀ k, k ≠ i → y k = x k)
    (hx : Function.Injective x) (hb : ∀ k, x k < 2*n) :
    D.term y = D.term x * t := by
  have hy : Function.Injective y := by
    intro p q heq
    by_cases hp : p=i
    · by_cases hq : q=i
      · exact hp.trans hq.symm
      rw [hp,he,ho q hq] at heq
      exact absurd heq (hb q).ne'
    by_cases hq : q=i
    · rw [hq,he,ho p hp] at heq
      exact absurd heq (hb p).ne
    exact hx ((ho p hp).symm.trans (heq.trans (ho q hq)))
  have hturn : (∏ p, ∏ q, D.turn x y p q) = ∏ j ∈ univ.erase i, D.r i j := by
    rw [prod_eq_single i]
    · rw [← mul_prod_erase _ _ (mem_univ i)]
      simp only [turn,lt_self_iff_false,false_and,ite_false,one_mul]
      refine prod_congr rfl fun j hj => ?_
      have ne := (mem_erase.mp hj).1
      have hn := hx.ne ne
      rw [hi] at hn
      simp [hi,he,ho j ne,hb j,Nat.pos_of_ne_zero hn]
    · intro p _ hp
      apply prod_eq_one
      intro q _
      rw [turn,ite_eq_right]
      by_cases hq : q=i
      · simp [hq,hi]
      rw [ho p hp,ho q hq]
      exact fun h => h.1.not_gt h.2
    simp
  have ha : D.a i ^ y i = D.a i ^ x i * D.a i ^ (2*n) := by rw [he,hi,pow_zero,one_mul]
  rw [term,term,h.change hx hy,hturn,step_product D i ha ho,← h.around i]
  ring

theorem Law.interchange (h : D.Law d t) (i j : Fin n)
    (hi : x j = x i + 1) (he : y i = x j) (he' : y j = x i)
    (ho : ∀ k, k ≠ i → k ≠ j → y k = x k) (hx : Function.Injective x)
    (hy : Function.Injective y) :
    D.term y = D.term x * D.r i j * D.a i * (D.a j)⁻¹ := by
  have hij : i ≠ j := by intro heq; rw [heq] at hi; omega
  have hturn (p q : Fin n) : x p < x q ∧ y q < y p ↔ p=i ∧ q=j := by
    constructor
    · intro hpq
      have bp (k : Fin n) : y k ≤ x k + 1 ∧ x k ≤ y k + 1 := by
        by_cases hk : k=i
        · rw [hk,he,hi]
          omega
        by_cases hj : k=j
        · rw [hj,he',hi]
          omega
        rw [ho k hk hj]
        omega
      have h₁ := bp p
      have h₂ := bp q
      have hp : p=i := by
        by_contra hn
        by_cases hq : p=j
        · rw [hq,he'] at hpq
          rw [hq,he'] at h₁
          omega
        rw [ho p hn hq] at hpq
        omega
      rw [hp,he] at hpq
      exact ⟨hp,hx (by omega)⟩
    rintro ⟨rfl,rfl⟩
    omega
  have ht : (∏ p, ∏ q, D.turn x y p q) = D.r i j := by
    rw [prod_eq_single i]
    · simp [turn,hturn]
    · intro p _ hp
      simp [turn,hturn,hp]
    simp
  have ha : (∏ k, D.a k ^ y k) =
      ∏ k, D.a k ^ x k * (if k=i then D.a i else 1) *
        (if k=j then (D.a j)⁻¹ else 1) := by
    refine prod_congr rfl fun k _ => ?_
    by_cases hk : k=i
    · simp [hk,hij,he,hi,pow_succ]
    by_cases hl : k=j
    · simp [hl,hij.symm,he',hi,pow_succ,h.plane j]
    simp [hk,hl,ho k hk hl]
  rw [term,term,h.change hx hy,ht,ha]
  simp only [prod_mul_distrib]
  simp
  ring

end Packet

end Quench.Bethe
end
