module

public import Quench.Local.FourSite

/-!
# Faithful moments of noncommuting variables

Equality of moments through order twice the degree transfers polynomial
identities. The two algebras, their states and their dimensions may differ.
Only the source of the zero test on the new algebra must be faithful.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.LocalQuench

variable {D A B : Type*} [Ring A] [Ring B] [Algebra ℂ A] [Algebra ℂ B]

/-- The same polynomial, with a degree bound, evaluated on two ordered tuples. -/
inductive Matched (X : D → A) (Y : D → B) (n : ℕ) : A → B → Prop
  | word (l : List D) (h : l.length ≤ n) : Matched X Y n (gap X l) (gap Y l)
  | sub {a a' b b'} : Matched X Y n a b → Matched X Y n a' b' →
      Matched X Y n (a - a') (b - b')
  | smul (r : ℂ) {a b} : Matched X Y n a b → Matched X Y n (r • a) (r • b)

namespace Matched

variable {X : D → A} {Y : D → B} {m n : ℕ} {a a' : A} {b b' : B}

theorem mono (h : Matched X Y m a b) (hm : m ≤ n) : Matched X Y n a b := by
  induction h with
  | word l hl => exact .word l (hl.trans hm)
  | sub _ _ ih ih' => exact ih.sub ih'
  | smul r _ ih => exact ih.smul r

theorem one : Matched X Y n 1 1 := word [] (Nat.zero_le _)

theorem single (X : D → A) (Y : D → B) (i : D) : Matched X Y 1 (X i) (Y i) := by
  simpa [gap] using (word (X := X) (Y := Y) [i] (n := 1) le_rfl)

theorem mul (h : Matched X Y m a b) (k : Matched X Y n a' b') :
    Matched X Y (m+n) (a * a') (b * b') := by
  induction h with
  | word l hl =>
    induction k with
    | word t ht =>
      have hw := word (X := X) (Y := Y) (n := m+n) (l ++ t)
        (by rw [List.length_append]; exact Nat.add_le_add hl ht)
      simpa [gap] using hw
    | sub _ _ ih ih' => rw [mul_sub, mul_sub]; exact ih.sub ih'
    | smul r _ ih => rw [mul_smul_comm, mul_smul_comm]; exact ih.smul r
  | sub _ _ ih ih' => rw [sub_mul, sub_mul]; exact ih.sub ih'
  | smul r _ ih => rw [smul_mul_assoc, smul_mul_assoc]; exact ih.smul r

theorem eval (h : Matched X Y n a b) {σ : A →ₗ[ℂ] ℂ} {τ : B →ₗ[ℂ] ℂ}
    (hm : ∀ l : List D, l.length ≤ n → σ (gap X l) = τ (gap Y l)) :
    σ a = τ b := by
  induction h with
  | word l hl => exact hm l hl
  | sub _ _ ih ih' => rw [map_sub, map_sub, ih, ih']
  | smul r _ ih => rw [map_smul, map_smul, ih]

variable [StarRing A] [StarRing B] [StarModule ℂ A] [StarModule ℂ B]

omit [Algebra ℂ A] [StarModule ℂ A] in
theorem reverse (h : ∀ i, star (X i) = X i) (l : List D) :
    star (gap X l) = gap X l.reverse := by
  induction l with
  | nil => simp [gap]
  | cons i l ih =>
    change star (X i * gap X l) = _
    rw [star_mul, ih, h]
    simp [gap]

theorem adjoint (h : Matched X Y n a b)
    (hx : ∀ i, star (X i) = X i) (hy : ∀ i, star (Y i) = Y i) :
    Matched X Y n (star a) (star b) := by
  induction h with
  | word l hl =>
    rw [reverse hx, reverse hy]
    exact .word _ (by rwa [List.length_reverse])
  | sub _ _ ih ih' => rw [star_sub, star_sub]; exact ih.sub ih'
  | smul r _ ih => rw [star_smul, star_smul]; exact ih.smul (star r)

/-- If the reference variables obey a degree n identity, a faithful second
system with the same ordered moments through degree 2n obeys it as well. -/
theorem identity (h : Matched X Y n a b)
    (hx : ∀ i, star (X i) = X i) (hy : ∀ i, star (Y i) = Y i)
    {σ : A →ₗ[ℂ] ℂ} {τ : B →ₗ[ℂ] ℂ} (hf : ∀ x, τ (star x * x) = 0 → x = 0)
    (hm : ∀ l : List D, l.length ≤ n+n → σ (gap X l) = τ (gap Y l))
    (ha : a = 0) : b = 0 := by
  apply hf
  rw [← ((h.adjoint hx hy).mul h).eval hm, ha, mul_zero, map_zero]

end Matched

end Quench.LocalQuench
end
