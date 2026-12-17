import Kpz.Yangian.RootCoordinates

/-!
# The spinor selection rule from Clifford relations

Multiplication of a Clifford monomial by a bivector removes,
adds or exchanges two indices. In the anticommutator the exchange
case vanishes. Only the changes of degree by two remain.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily

namespace Kpz.Yangian

variable {m : ℕ} {L : Type*}

/-- The monomial convention allows arbitrary signs for the ordering
of each set of indices. -/
structure Clifford (L : Type*) (m : ℕ) where
  γ : L → One m
  word : Finset L → One m
  square : ∀ i, γ i * γ i = 1
  anti : ∀ i j, i ≠ j → γ i * γ j = -(γ j * γ i)
  empty : word ∅ = 1
  insert_word [DecidableEq L] : ∀ i X, i ∉ X → ∃ c : ℂ, c ≠ 0 ∧ word (insert i X) = c • (γ i * word X)

namespace Clifford

variable (C : Clifford L m) {p q : L} {X : Finset L}

def bivector (p q : L) := C.γ p * C.γ q

def act (p q : L) (X : Finset L) := C.bivector p q * C.word X + C.word X * C.bivector p q

lemma commute_other {i : L} (hi : i ≠ p) (hj : i ≠ q) :
    C.γ i * C.bivector p q = C.bivector p q * C.γ i := by
  rw [bivector,← mul_assoc,C.anti _ _ hi,neg_mul,mul_assoc,C.anti _ _ hj,mul_neg,neg_neg,mul_assoc]

lemma anticommute_first (hpq : p ≠ q) :
    C.γ p * C.bivector p q = -(C.bivector p q * C.γ p) := by
  rw [bivector,mul_assoc (C.γ p) (C.γ q),C.anti q p hpq.symm,mul_neg,neg_neg]

lemma bivector_square (hpq : p ≠ q) : C.bivector p q * C.bivector p q = -1 := by
  rw [bivector,mul_assoc,← mul_assoc (C.γ q),C.anti q p hpq.symm,neg_mul,mul_neg,
    mul_assoc (C.γ p) (C.γ q),C.square,mul_one,C.square]

variable [DecidableEq L]

lemma commute_outside (hp : p ∉ X) (hq : q ∉ X) :
    C.word X * C.bivector p q = C.bivector p q * C.word X := by
  induction X using Finset.induction_on with
  | empty => rw [C.empty,one_mul,mul_one]
  | @insert i X hi ih =>
    obtain ⟨c,_,hc⟩ := C.insert_word i X hi
    rw [Finset.mem_insert,not_or] at hp hq
    rw [hc,smul_mul_assoc,mul_smul_comm,mul_assoc,ih hp.2 hq.2,← mul_assoc,
      C.commute_other (Ne.symm hp.1) (Ne.symm hq.1),mul_assoc]

lemma act_one (hpq : p ≠ q) (hp : p ∈ X) (hq : q ∉ X) : C.act p q X = 0 := by
  obtain ⟨c,_,hc⟩ := C.insert_word p (X.erase p) (Finset.notMem_erase _ _)
  rw [Finset.insert_erase hp] at hc
  have he := C.commute_outside (p := p) (q := q) (X := X.erase p)
    (Finset.notMem_erase _ _) (fun h => hq (Finset.mem_of_mem_erase h))
  rw [act,hc,mul_smul_comm,smul_mul_assoc,mul_assoc (C.γ p),he,
    ← mul_assoc (C.γ p),C.anticommute_first hpq,neg_mul,mul_assoc,smul_neg,add_neg_cancel]

lemma two_insert (hpq : p ≠ q) (hp : p ∉ X) (hq : q ∉ X) :
    ∃ c : ℂ, c ≠ 0 ∧ C.word (insert p (insert q X)) = c • (C.bivector p q * C.word X) := by
  obtain ⟨c,hc,he⟩ := C.insert_word p (insert q X) (by simp [hpq,hp])
  obtain ⟨b,hb,hf⟩ := C.insert_word q X hq
  exact ⟨c*b,mul_ne_zero hc hb,by rw [he,hf,mul_smul_comm,smul_smul,bivector,mul_assoc]⟩

lemma act_outside (hpq : p ≠ q) (hp : p ∉ X) (hq : q ∉ X) :
    ∃ Y, Y.card = X.card + 2 ∧ ∃ c : ℂ, C.act p q X = c • C.word Y := by
  obtain ⟨c,hc,he⟩ := C.two_insert hpq hp hq
  refine ⟨insert p (insert q X),?_,(2 : ℂ) * c⁻¹,?_⟩
  · rw [Finset.card_insert_of_notMem (by simp [hp,hpq]), Finset.card_insert_of_notMem hq]
  rw [act,C.commute_outside hp hq,he,← smul_smul,inv_smul_smul₀ hc,two_smul]

lemma act_inside (hpq : p ≠ q) (hp : p ∈ X) (hq : q ∈ X) :
    ∃ Y, X.card = Y.card + 2 ∧ ∃ c : ℂ, C.act p q X = c • C.word Y := by
  let Y := (X.erase p).erase q
  have hq' : q ∈ X.erase p := Finset.mem_erase.mpr ⟨hpq.symm,hq⟩
  have hy : p ∉ Y := fun h => Finset.notMem_erase p X (Finset.mem_of_mem_erase h)
  have hz : q ∉ Y := Finset.notMem_erase _ _
  have he : insert p (insert q Y) = X := by
    dsimp [Y]
    rw [Finset.insert_erase hq',Finset.insert_erase hp]
  obtain ⟨c,_,hc⟩ := C.two_insert hpq hy hz
  rw [he] at hc
  refine ⟨Y,?_, -(2*c),?_⟩
  · conv_lhs => rw [← he]
    rw [Finset.card_insert_of_notMem (by simp [hpq,hy]),Finset.card_insert_of_notMem hz]
  rw [act,hc,mul_smul_comm,smul_mul_assoc,mul_assoc (C.bivector p q) (C.word Y),
    C.commute_outside hy hz,← mul_assoc,C.bivector_square hpq,neg_one_mul,
    neg_smul,← smul_smul,two_smul,smul_neg,neg_add]

theorem degree_change (hpq : p ≠ q) (hne : C.act p q X ≠ 0) :
    ∃ Y, (Y.card = X.card + 2 ∨ X.card = Y.card + 2) ∧ ∃ c : ℂ, C.act p q X = c • C.word Y := by
  by_cases hp : p ∈ X <;> by_cases hq : q ∈ X
  · obtain ⟨Y,hY,h⟩ := C.act_inside hpq hp hq
    exact ⟨Y,.inr hY,h⟩
  · exact (hne (C.act_one hpq hp hq)).elim
  · have hh := C.act_one hpq.symm hq hp
    rw [act,bivector,C.anti q p hpq.symm,neg_mul,mul_neg,← neg_add,neg_eq_zero] at hh
    exact (hne hh).elim
  obtain ⟨Y,hY,h⟩ := C.act_outside hpq hp hq
  exact ⟨Y,.inl hY,h⟩

end Clifford

end Kpz.Yangian
