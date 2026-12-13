module

public import Quench.Local.OrderedMoments
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# A conditional spin flip with a colour-symmetric potential

We calculate products of the changes in the environment Hamiltonian as
the pinned colour varies. Two degree-two identities in these changes force
the coupling relation for three or more colours.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.LocalQuench

open Matrix ComplexConjugate

namespace Flip

variable {C : Type*} [DecidableEq C]

def ind (a b : C) : ℂ := if a = b then 1 else 0

theorem ind_self (a : C) : ind a a = 1 := by simp [ind]
theorem ind_ne {a b : C} (h : a ≠ b) : ind a b = 0 := by simp [ind, h]

/-- Remove the common all-ones part of the spin flip.
Here x = z-1 and D is the bare potential plus |x|². -/
def W (x D : ℂ) (a : C) : Matrix C C ℂ :=
  .of fun i j => conj x * ind i a + x * ind j a + D * ind i a * ind j a

theorem W_apply (x D : ℂ) (a i j : C) : W x D a i j =
    conj x * ind i a + x * ind j a + D * ind i a * ind j a := rfl

theorem coupling (x b : ℂ) (a i j : C) :
    (1 + conj x * ind i a) * (1 + x * ind j a) + b * ind i a * ind j a =
      1 + W x (b + x * conj x) a i j := by
  rw [W_apply]; ring

/-- Conditional Hamiltonian differences at a fixed reference colour. -/
def Y (x D : ℂ) (b a : C) := W x D a - W x D b

theorem W_hermitian (x D : ℂ) (hd : conj D = D) (a : C) :
    star (W x D a) = W x D a := by
  ext i j
  have hi (s t : C) : conj (ind s t) = ind s t := by simp [ind, apply_ite]
  simp only [Matrix.star_eq_conjTranspose, conjTranspose_apply, W_apply, Complex.star_def,
    map_add, map_mul, hi, hd, starRingEnd_self_apply]
  ring

theorem Y_hermitian (x D : ℂ) (hd : conj D = D) (b a : C) :
    star (Y x D b a) = Y x D b a := by
  rw [Y, star_sub, W_hermitian x D hd, W_hermitian x D hd]

variable [Fintype C]

theorem sum_ind (a : C) : ∑ k, ind k a = 1 := by simp [ind]

theorem sum_pair (a c : C) : ∑ k, ind k a * ind k c = ind a c := by
  simp [ind, eq_comm]

def skew (C : Type*) [Fintype C] (x D : ℂ) : ℂ :=
  Fintype.card C * x * conj x + D * (x + conj x)

omit [DecidableEq C] in
theorem skew_phase {x : ℂ} (h : (1+x) * (1+conj x) = 1) (D : ℂ) :
    skew C x D = (Fintype.card C - D) * (x * conj x) := by
  unfold skew
  linear_combination D * h

theorem product (x D : ℂ) (a c i j : C) :
    (W x D a * W x D c) i j =
      conj x ^ 2 * ind i a + x ^ 2 * ind j c +
      skew C x D * ind i a * ind j c + ind a c * (x * conj x + D *
        (conj x * ind i a + x * ind j c + D * ind i a * ind j c)) := by
  have term (k : C) :
      W x D a i k * W x D c k j =
        (x * conj x * ind i a * ind j c) +
        (x + D * ind i a) * (x * ind j c) * ind k a +
        (conj x * ind i a) * (conj x + D * ind j c) * ind k c +
        ((x + D * ind i a) * (conj x + D * ind j c)) * (ind k a * ind k c) := by
    rw [W_apply, W_apply]
    ring
  simp only [Matrix.mul_apply, term, sum_add_distrib, ← mul_sum,
    sum_ind, sum_pair, sum_const, card_univ, nsmul_eq_mul, skew]
  ring

theorem y_product (x D : ℂ) {a b c : C} (ha : a ≠ b) (hc : c ≠ b) (i j : C) :
    (Y x D b a * Y x D b c) i j =
      skew C x D * (ind i a - ind i b) * (ind j c - ind j b) +
      ind a c * (x * conj x + D * W x D a i j) +
      (x * conj x + D * W x D b i j) := by
  simp only [Y, sub_mul, mul_sub, Matrix.sub_apply, product, ind_ne ha, ind_ne hc.symm,
    ind_self, W_apply]
  by_cases h : a = c
  · subst c; ring
  · rw [ind_ne h]; ring

/-- The right commutator at the a,c entry. -/
theorem commutator (x D : ℂ) {a b c : C} (ha : a ≠ b) (hc : c ≠ b) (hac : a ≠ c) :
    (Y x D b a * Y x D b c - Y x D b c * Y x D b a) a c = skew C x D := by
  simp only [Matrix.sub_apply, y_product x D ha hc, y_product x D hc ha, ind_self,
    ind_ne ha, ind_ne hc, ind_ne hac, ind_ne hac.symm]
  ring

theorem square_sub (x D : ℂ) {a b c : C} (ha : a ≠ b) (hc : c ≠ b)
    (hk : skew C x D = 0) : Y x D b a * Y x D b a - Y x D b c * Y x D b c =
      D • (Y x D b a - Y x D b c) := by
  ext i j
  simp only [Matrix.sub_apply, y_product x D ha ha, y_product x D hc hc,
    hk, ind_self, Matrix.smul_apply, smul_eq_mul]
  simp only [Y, Matrix.sub_apply]
  ring


theorem ordinary_commute (B : ℂ) {a b c : C} (ha : a ≠ b) (hc : c ≠ b) (hac : a ≠ c) :
    Y 0 B b a * Y 0 B b c - Y 0 B b c * Y 0 B b a = 0 := by
  ext i j
  simp [Matrix.sub_apply, y_product 0 B ha hc, y_product 0 B hc ha, ind_ne hac,
    ind_ne hac.symm, skew]

omit [Fintype C] in
theorem of_flat (x D : ℂ) {a b c : C} (ha : a ≠ b) (hc : c ≠ b) (hac : a ≠ c)
    (h : Y x D b a - Y x D b c = 0) : x = 0 ∧ D = 0 := by
  have he (i j) := congrArg (fun A : Matrix C C ℂ => A i j) h
  have hx := he b a
  simp only [Y, Matrix.sub_apply, W_apply, ind_ne ha.symm, ind_ne hc.symm,
    ind_ne hac, ind_self, Matrix.zero_apply] at hx
  have h₁ : x = 0 := by linear_combination hx
  have hd := he a a
  simp [Y, W_apply, h₁, ind_ne ha, ind_ne hac, ind_self] at hd
  exact ⟨h₁, hd⟩

end Flip

end Quench.LocalQuench
end
