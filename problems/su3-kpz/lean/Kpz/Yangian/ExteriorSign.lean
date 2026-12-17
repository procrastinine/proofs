import Kpz.Yangian.ExteriorHighest

/-!
# The swap sign from transposition of exterior operators

Use the invariant pairing on each exterior degree, multiplied by
the corresponding power of i. Its transpose exchanges C and D,
multiplying each by i. A doubled factor changes sign, whereas each
pair of successive single factors is preserved. On primitive forms
of degree r the identification with a tensor square contributes
the additional sign (−1)ʳ.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily

namespace Kpz.Yangian.Fermions

variable {m n : ℕ} {F : Fermions m n}

/-- Transposition relative to the degree-scaled invariant pairing. -/
structure Transpose (F : Fermions m n) where
  op : One m →ₗ[ℂ] One m
  unit : op 1 = 1
  mul : ∀ X Y, op (X * Y) = op Y * op X
  creation : ∀ i, op (F.C i) = Complex.I • F.D i
  annihilation : ∀ i, op (F.D i) = Complex.I • F.C i

lemma commute_product {X Y : One m}
    (h₁ : ∀ j, F.C j * X = -(X * F.C j)) (h₂ : ∀ j, F.C j * Y = -(Y * F.C j))
    (h₃ : ∀ j, F.D j * X = -(X * F.D j)) (h₄ : ∀ j, F.D j * Y = -(Y * F.D j))
    (a l : ℕ) : Commute (F.product a 0 l) (X * Y) := by
  induction l with
  | zero => rw [product]; exact Commute.one_left _
  | succ l ih =>
    rw [product_next, factor]
    have hc : Commute (F.C l) (X * Y) := anti_even (h₁ l) (h₂ l)
    have hd : Commute (F.D l) (X * Y) := anti_even (h₃ l) (h₄ l)
    split
    · exact ih.mul_left (hc.mul_left hd)
    exact ih.mul_left (hc.add_left hd)

namespace Transpose

variable (T : Transpose F)

lemma doubled (i : ℕ) : T.op (F.C i * F.D i) = -(F.C i * F.D i) := by
  rw [T.mul, T.annihilation, T.creation, smul_mul_assoc, mul_smul_comm, smul_smul,
    Complex.I_mul_I, neg_one_smul]

lemma single (i : ℕ) : T.op (F.B i) = Complex.I • F.B i := by
  rw [B, map_add, T.annihilation, T.creation, ← smul_add, add_comm]

lemma two_singles (i j : ℕ) : T.op (F.B i * F.B j) = F.B i * F.B j := by
  rw [T.mul, T.single, T.single, smul_mul_assoc, mul_smul_comm, smul_smul,
    Complex.I_mul_I, neg_one_smul, F.BB j i, neg_neg]

lemma doubled_product {a l : ℕ} (h : l ≤ a) :
    T.op (F.product a 0 l) = (-1 : ℂ)^l • F.product a 0 l := by
  induction l with
  | zero => rw [product, T.unit, pow_zero, one_smul]
  | succ l ih =>
    have hc := commute_product (fun j => F.CC j l) (fun j => F.CD j l)
      (fun j => F.DC j l) (fun j => F.DD j l) a l
    rw [product_next, factor, ite_eq_left (show l < a from h), T.mul, T.doubled, ih (by omega),
      neg_mul, mul_smul_comm, ← hc.eq, pow_succ, mul_neg_one, neg_smul]

lemma product_sign (a v : ℕ) :
    T.op (F.product a 0 (a+2*v)) = (-1 : ℂ)^a • F.product a 0 (a+2*v) := by
  induction v with
  | zero => simpa only [mul_zero,add_zero] using T.doubled_product (le_refl a)
  | succ v ih =>
    let l := a+2*v
    have hc := commute_product (fun j => F.CB j l) (fun j => F.CB j (l+1))
      (fun j => F.DB j l) (fun j => F.DB j (l+1)) a l
    have he : F.product a 0 (a+2*(v+1)) = F.product a 0 l * (F.B l * F.B (l+1)) := by
      rw [show a+2*(v+1)=l+1+1 by omega, product_next, product_next,
        factor, factor, ite_eq_right (show ¬l<a by omega),
        ite_eq_right (show ¬l+1<a by omega), mul_assoc]
    rw [he, T.mul, T.two_singles, show T.op (F.product a 0 l) = _ from ih,
      mul_smul_comm, ← hc.eq]

theorem two_columns {u v : ℕ} (h : v ≤ u) :
    T.op (F.product (u-v) 0 (u+v)) = (-1 : ℂ)^(u-v) • F.product (u-v) 0 (u+v) := by
  rw [show u+v=u-v+2*v by omega, T.product_sign]

end Transpose

lemma physical_sign {r u v : ℕ} (hu : u ≤ r) (hv : v ≤ u) :
    (-1 : ℂ)^r * (-1 : ℂ)^(u-v) = (↑((-1 : ℝ)^((r-u+v)%2)) : ℂ) := by
  rw [← pow_add, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
    show r+(u-v)=2*((r+(u-v))/2)+(r-u+v)%2 by omega, pow_add, pow_mul]
  norm_num

end Kpz.Yangian.Fermions
