module

public import Monitored.Gates
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Transmission of two directions

We use the matrix of two-by-two minors in the basis indexed by
increasing pairs. The norm estimates below are for the square of the
Hilbert–Schmidt norm. This convention avoids square roots in the
composition and averaging identities.
-/

@[expose] public section
noncomputable section

open Finset
open scoped ComplexConjugate

namespace Monitored

variable {I J K : Type*}

def mass [Fintype I] [Fintype J] (M : Matrix I J ℂ) : ℝ :=
  ∑ j, ∑ i, Complex.normSq (M i j)

theorem mass_nonneg [Fintype I] [Fintype J] (M : Matrix I J ℂ) : 0 ≤ mass M :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _

@[simp]
theorem mass_zero [Fintype I] [Fintype J] : mass (0 : Matrix I J ℂ) = 0 := by
  simp [mass]

theorem mass_eq_zero [Fintype I] [Fintype J] (M : Matrix I J ℂ) : mass M = 0 ↔ M = 0 := by
  constructor
  · intro h
    ext i j
    have hj := (sum_eq_zero_iff_of_nonneg (fun j _ => sum_nonneg
      (fun i _ => Complex.normSq_nonneg (M i j)))).mp h j (mem_univ _)
    exact Complex.normSq_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
      (fun i _ => Complex.normSq_nonneg (M i j))).mp hj i (mem_univ _))
  · rintro rfl
    exact mass_zero

theorem mass_gram [Fintype I] [Fintype J] (M : Matrix I J ℂ) :
    (mass M : ℂ) = (M.conjTranspose * M).trace := by
  simp [mass, Matrix.trace, Matrix.mul_apply, Complex.normSq_eq_conj_mul_self]

variable [LinearOrder I] [LinearOrder J] [LinearOrder K]

abbrev Pair (I : Type*) [LinearOrder I] := {p : I × I // p.1 < p.2}

theorem sum_pairs [Fintype I] {T : Type*} [AddCommMonoid T] (f : I → I → T)
    (h : ∀ i, f i i = 0) :
    ∑ i, ∑ j, f i j =
      ∑ p : Pair I, (f p.val.1 p.val.2 + f p.val.2 p.val.1) := by
  have aux (g : I → I → T) :
      ∑ p : Pair I, g p.val.1 p.val.2 = ∑ i, ∑ j, if i < j then g i j else 0 := by
    rw [← Fintype.sum_prod_type' (fun i j => if i < j then g i j else 0)]
    rw [← sum_filter]
    exact (sum_subtype _ (by simp) (fun p : I × I => g p.1 p.2)).symm
  rw [sum_add_distrib, aux f, aux (fun i j => f j i),
    sum_comm (f := fun i j => if i < j then f j i else 0), ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h' | rfl | h'
  · simp [h', h'.not_gt]
  · simp [h]
  · simp [h', h'.not_gt]

theorem twice_card_pair [Fintype I] :
    2 * (Fintype.card (Pair I) : ℝ) =
      (Fintype.card I : ℝ) * (Fintype.card I - 1 : ℝ) := by
  have h := sum_pairs (fun i j : I => (1 : ℝ) - if i = j then 1 else 0) (by simp)
  have hj (p : Pair I) : p.val.1 ≠ p.val.2 := p.property.ne
  simp [hj, Ne.symm (hj _), sum_sub_distrib] at h
  linarith

def wedge (M : Matrix I J ℂ) : Matrix (Pair I) (Pair J) ℂ :=
  Matrix.of fun p q => M p.val.1 q.val.1 * M p.val.2 q.val.2 -
      M p.val.1 q.val.2 * M p.val.2 q.val.1

@[simp]
theorem wedge_conjTranspose (M : Matrix I J ℂ) :
    wedge M.conjTranspose = (wedge M).conjTranspose := by
  ext p q
  simp [wedge, mul_comm]

theorem wedge_mul [Fintype J] (A : Matrix I J ℂ) (B : Matrix J K ℂ) :
    wedge (A * B) = wedge A * wedge B := by
  ext p q
  simp only [wedge, Matrix.of_apply, Matrix.mul_apply, sum_mul_sum,
    ← sum_sub_distrib]
  rw [sum_pairs _ (by intro i; ring)]
  refine sum_congr rfl fun j _ => ?_
  ring

@[simp]
theorem wedge_one : wedge (1 : Matrix I I ℂ) = 1 := by
  ext p q
  have h (x : Pair I) : x.val.1 < x.val.2 := x.property
  by_cases h' : p = q
  · subst q
    simp [wedge, Matrix.one_apply, (h p).ne']
  have h₁ : p.val.1 ≠ q.val.1 ∨ p.val.2 ≠ q.val.2 := by
    by_contra! he
    exact h' (Subtype.ext (Prod.ext he.1 he.2))
  have h₂ : p.val.1 ≠ q.val.2 ∨ p.val.2 ≠ q.val.1 := by
    by_contra! he
    exact (h q).not_gt (by simpa [he.1, he.2] using h p)
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;>
    simp [wedge, Matrix.one_apply, h', h₁, h₂]

variable [Fintype I] [Fintype J]

omit [LinearOrder I] [LinearOrder J] in
def colMass (M : Matrix I J ℂ) (j : J) := ∑ i, Complex.normSq (M i j)

omit [LinearOrder I] [LinearOrder J] [Fintype J] in
theorem colMass_nonneg (M : Matrix I J ℂ) (j : J) : 0 ≤ colMass M j :=
  sum_nonneg fun _ _ => Complex.normSq_nonneg _

omit [LinearOrder I] [LinearOrder J] [Fintype J] in
theorem colMass_eq (M : Matrix I J ℂ) (j : J) :
    (colMass M j : ℂ) = (M.conjTranspose * M) j j := by
  simp [colMass, Complex.normSq_eq_conj_mul_self, Matrix.mul_apply]

omit [LinearOrder I] [LinearOrder J] [Fintype J] in
theorem gram_symm (M : Matrix I J ℂ) (j k : J) :
    conj ((M.conjTranspose * M) j k) = (M.conjTranspose * M) k j := by
  simp [Matrix.mul_apply, mul_comm]

omit [Fintype J] in
theorem wedge_column (M : Matrix I J ℂ) (p : Pair J) :
    colMass (wedge M) p =
      colMass M p.val.1 * colMass M p.val.2 -
        Complex.normSq ((M.conjTranspose * M) p.val.1 p.val.2) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub, Complex.ofReal_mul, colMass_eq, colMass_eq, colMass_eq,
    Complex.normSq_eq_conj_mul_self, gram_symm, ← wedge_conjTranspose, ← wedge_mul]
  simp [wedge, mul_comm]

theorem wedge_mass_identity (M : Matrix I J ℂ) :
    2 * mass (wedge M) = mass M ^ 2 - mass (M.conjTranspose * M) := by
  let f := fun j k => colMass M j * colMass M k -
      Complex.normSq ((M.conjTranspose * M) j k)
  have hd (j : J) : f j j = 0 := by
    simp [f, ← colMass_eq]
  have he (j k : J) : f j k = f k j := by
    simp only [f, ← gram_symm M j k, Complex.normSq_conj, mul_comm]
  have h := sum_pairs f hd
  have hp (p : Pair J) : f p.val.1 p.val.2 = colMass (wedge M) p := (wedge_column M p).symm
  rw [show (∑ p : Pair J, (f p.val.1 p.val.2 + f p.val.2 p.val.1)) =
          2 * mass (wedge M) by
        rw [two_mul, mass, ← sum_add_distrib]
        exact sum_congr rfl fun p _ => by rw [he p.val.2, hp]; rfl] at h
  rw [← h, sq, show mass M = ∑ j, colMass M j from rfl, sum_mul_sum]
  unfold f
  simp only [sum_sub_distrib]
  unfold mass
  rw [sum_comm (f := fun i j => Complex.normSq ((M.conjTranspose * M) i j))]

omit [LinearOrder I] [LinearOrder J] in
theorem gram_mass_lower (M : Matrix I J ℂ) :
    mass M ^ 2 ≤ Fintype.card J * mass (M.conjTranspose * M) := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset J) (fun _ => (1 : ℝ)) (colMass M)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  refine sum_le_sum fun j _ => ?_
  have h' := single_le_sum (f := fun i => Complex.normSq ((M.conjTranspose * M) i j))
    (fun i _ => Complex.normSq_nonneg _) (mem_univ j)
  simpa [← colMass_eq, sq] using h'

theorem wedge_mass_upper [Nonempty J] (M : Matrix I J ℂ) :
    mass (wedge M) ≤ Fintype.card (Pair J) * (mass M / Fintype.card J) ^ 2 := by
  have hh : (0 : ℝ) < Fintype.card J := by positivity
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  have h := wedge_mass_identity M
  have h' := twice_card_pair (I := J)
  have h'' := mul_le_mul_of_nonneg_left (gram_mass_lower M) hh.le
  nlinarith only [h'', congrArg (· * (Fintype.card J : ℝ)^2) h,
    congrArg (· * mass M ^ 2) h']

end Monitored
