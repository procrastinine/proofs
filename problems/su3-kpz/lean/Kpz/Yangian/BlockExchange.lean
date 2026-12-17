import Kpz.Yangian.Exchanges

/-!
# Exchanging one factor with a tensor product

A factor carries its spin and its level-one operator. They can include
a rapidity shift or an intrinsic correction. An exchange through two
successive factors is an exchange through their ordered coproduct.
All the operators are already on the common space.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped BigOperators

namespace Kpz.Yangian

variable {N : ℕ} {G : LieAlg N}
  {ι : Type*} [Fintype ι] [DecidableEq ι]

structure BlockExchange (G : LieAlg N) (A D B E : Fin N → Mat ι) (U : Mat ι) : Prop where
  spin : ∀ a, Commute U (A a + B a)
  order : ∀ a, U * (D a + E a + twist G A B a) = (D a + E a - twist G A B a) * U

variable {A B C D E F : Fin N → Mat ι} {U V : Mat ι}

lemma twist_distribute (A B C : Fin N → Mat ι) (a : Fin N) :
    twist G A (B+C) a = twist G A B a + twist G A C a := by
  simp only [twist, Pi.add_apply, mul_add, smul_add, Finset.sum_add_distrib]

lemma BlockExchange.step (h : BlockExchange G A D B E U)
    (hC : ∀ a, Commute U (C a)) (hF : ∀ a, Commute U (F a)) (a : Fin N) :
    Step U (A a + B a + C a) (D a + E a + F a) (twist G A B a)
      (twist G A C a + twist G B C a) := by
  refine ⟨(h.spin a).add_right (hC a),?_,commute_twist_sum h.spin hC a⟩
  rw [add_right_comm,mul_add,h.order,(hF a).eq,← add_mul]
  congr 1
  abel

theorem BlockExchange.join (h : BlockExchange G A D B E U) (k : BlockExchange G A D C F V)
    (hC : ∀ a, Commute U (C a)) (hF : ∀ a, Commute U (F a))
    (kB : ∀ a, Commute V (B a)) (kE : ∀ a, Commute V (E a))
    (hBC : ∀ b c, Commute (B b) (C c)) :
    BlockExchange G A D (B+C) (E+F+twist G B C) (V*U) := by
  have l := h.step hC hF
  have r := k.step kB kE
  constructor
  · intro a
    simp only [Pi.add_apply,← add_assoc]
    refine Commute.mul_left ?_ (l a).total
    rw [add_right_comm]
    exact (r a).total
  intro a
  have ht := (r a).minus
  rw [twist_flip (G := G) (L := C) (R := B) (fun b c => (hBC b c).symm.eq)] at ht
  simp only [Pi.add_apply,twist_distribute]
  rw [mul_assoc,show D a + (E a + F a + twist G B C a) + (twist G A B a + twist G A C a) =
    D a + E a + F a + twist G A B a + (twist G A C a + twist G B C a) by abel,
    (l a).plus,← mul_assoc]
  rw [show D a + E a + F a - twist G A B a + (twist G A C a + twist G B C a) =
    D a + F a + E a + twist G A C a - (twist G A B a + -twist G B C a) by abel,
    ht,mul_assoc]
  congr 1
  abel

end Kpz.Yangian
