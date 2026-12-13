module

public import Mbl.LateTime.Resonance
public import Mbl.Memory.Protection
public import Mbl.Memory.Bounds

/-!
# The mean of a squared commutator

For two Hermitian involutions the squared commutator is twice the
identity minus the out-of-time-ordered product and its adjoint.
If both diagonals vanish, the entire averaged product vanishes.
Convergence to twice the identity thus holds for every initial state.
-/

@[expose] public section
noncomputable section

open Matrix Filter
open scoped Topology Matrix.Norms.L2Operator

namespace Mbl.LateTime

open Memory

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H U A B X : Matrix ι ι ℂ} {E : ι → ℝ}

def otoc (H A B : Matrix ι ι ℂ) (t : ℝ) :=
  orbit H A t * B * orbit H A t * B

def commutatorSquare (H A B : Matrix ι ι ℂ) (t : ℝ) :=
  star (orbit H A t * B - B * orbit H A t) * (orbit H A t * B - B * orbit H A t)

def squareFromProduct (X : Matrix ι ι ℂ) := 1 + 1 - X - star X

def pairProduct (U A B : Matrix ι ι ℂ) :=
  coords (star U) (pairPart (coords U A) (coords U B) (coords U A)) * B

lemma square_eq (hA : A.IsHermitian) (ha : A * A = 1)
    (hB : B.IsHermitian) (hb : B * B = 1) :
    star (A * B - B * A) * (A * B - B * A) = squareFromProduct (A * B * A * B) := by
  have h₁ : B * A * (A * B) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc A, ha, one_mul, hb]
  have h₂ : A * B * (B * A) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, hb, one_mul, ha]
  simp only [squareFromProduct, star_sub, star_mul, hA.isSelfAdjoint.star_eq,
    hB.isSelfAdjoint.star_eq]
  rw [sub_mul, mul_sub, mul_sub, h₁, h₂]
  simp only [Matrix.mul_assoc]
  abel

theorem square_orbit (hH : H.IsHermitian) (ha : A * A = 1) (t : ℝ) :
    orbit H A t * orbit H A t = 1 := by
  rw [← orbit_mul hH.isSelfAdjoint, ha]
  exact orbit_eq_of_commute hH.isSelfAdjoint (Commute.one_right _) t

theorem commutator_eq (hH : H.IsHermitian) (hA : A.IsHermitian) (ha : A * A = 1)
    (hB : B.IsHermitian) (hb : B * B = 1) :
    commutatorSquare H A B = fun t => squareFromProduct (otoc H A B t) :=
  funext fun t => square_eq (orbit_hermitian H hA t) (square_orbit hH ha t) hB hb

theorem HasMean.commutator (hm : HasMean (otoc H A B) X)
    (hH : H.IsHermitian) (hA : A.IsHermitian) (ha : A * A = 1)
    (hB : B.IsHermitian) (hb : B * B = 1) :
    HasMean (commutatorSquare H A B) (squareFromProduct X) := by
  rw [commutator_eq hH hA ha hB hb]
  exact ((HasMean.const (1 + 1)).sub hm).sub hm.adjoint

theorem otoc_mean_on (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (h : NonresonantOn E (coords U A) (coords U B) (coords U A)) :
    HasMean (otoc H A B) (pairProduct U A B) :=
  (pair_mean hU hE h).mul_const _

theorem otoc_mean (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (h : Nonresonant E) (A B : Matrix ι ι ℂ) :
    HasMean (otoc H A B) (pairProduct U A B) :=
  otoc_mean_on hU hE (h.on _ _ _)

theorem hermitian_of_levels (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E) :
    H.IsHermitian := by
  rw [← coords_inv hU H, hE]
  exact coords_hermitian _ (realDiag_hermitian _)

theorem commutator_mean_on (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (h : NonresonantOn E (coords U A) (coords U B) (coords U A))
    (hA : A.IsHermitian) (ha : A * A = 1) (hB : B.IsHermitian) (hb : B * B = 1) :
    HasMean (commutatorSquare H A B) (squareFromProduct (pairProduct U A B)) :=
  (otoc_mean_on hU hE h).commutator (hermitian_of_levels hU hE) hA ha hB hb

theorem commutator_mean (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (h : Nonresonant E)
    (hA : A.IsHermitian) (ha : A * A = 1) (hB : B.IsHermitian) (hb : B * B = 1) :
    HasMean (commutatorSquare H A B) (squareFromProduct (pairProduct U A B)) :=
  commutator_mean_on hU hE (h.on _ _ _) hA ha hB hb

theorem otoc_zero_on (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (h : NonresonantOn E (coords U A) (coords U B) (coords U A))
    (hA : ∀ i, coords U A i i = 0) (hB : ∀ i, coords U B i i = 0) :
    HasMean (otoc H A B) 0 := by
  have hm := otoc_mean_on hU hE h
  rw [pairProduct, pairPart_zero hA hB, coords, mul_zero, zero_mul, zero_mul] at hm
  exact hm

theorem otoc_zero (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (h : Nonresonant E) (hA : ∀ i, coords U A i i = 0) (hB : ∀ i, coords U B i i = 0) :
    HasMean (otoc H A B) 0 :=
  otoc_zero_on hU hE (h.on _ _ _) hA hB

/-- For signs with zero energy-basis diagonals, the actual operator
limit is independent of the initial state and of the distance between
the supports. -/
theorem commutator_two_on (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (h : NonresonantOn E (coords U A) (coords U B) (coords U A))
    (hA : A.IsHermitian) (ha : A * A = 1) (hB : B.IsHermitian) (hb : B * B = 1)
    (hd : ∀ i, coords U A i i = 0) (hg : ∀ i, coords U B i i = 0) :
    HasMean (commutatorSquare H A B) (1 + 1) := by
  simpa only [squareFromProduct, sub_zero, star_zero] using
    (otoc_zero_on hU hE h hd hg).commutator (hermitian_of_levels hU hE) hA ha hB hb

theorem commutator_two (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (h : Nonresonant E)
    (hA : A.IsHermitian) (ha : A * A = 1) (hB : B.IsHermitian) (hb : B * B = 1)
    (hd : ∀ i, coords U A i i = 0) (hg : ∀ i, coords U B i i = 0) :
    HasMean (commutatorSquare H A B) (1 + 1) :=
  commutator_two_on hU hE (h.on _ _ _) hA ha hB hb hd hg

end Mbl.LateTime
