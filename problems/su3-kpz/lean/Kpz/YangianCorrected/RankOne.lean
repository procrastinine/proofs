import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.LinearCombination

/-!
# Rank-one Yangian charges

For the rank-one Serre relation it is convenient to double the generators
of level one. This makes the coproduct integral, so the algebraic identities
below hold over any associative ring.
-/

noncomputable section
namespace Kpz.Yangian.Corrected

inductive Axis where
  | e | f | h
  deriving DecidableEq

attribute [local instance 100] LieRing.ofAssociativeRing
open Axis

abbrev Triple (A : Type*) := Axis → A

variable {A : Type*} [Ring A] {q p j l : Triple A}

/-- The structure constants of the standard rank-one basis. -/
structure Coefficients (q j k : Triple A) : Prop where
  ee : ⁅q e, j e⁆ = 0
  ef : ⁅q e, j f⁆ = k h
  eh : ⁅q e, j h⁆ = -(2 * k e)
  fe : ⁅q f, j e⁆ = -k h
  ff : ⁅q f, j f⁆ = 0
  fh : ⁅q f, j h⁆ = 2 * k f
  he : ⁅q h, j e⁆ = 2 * k e
  hf : ⁅q h, j f⁆ = -(2 * k f)
  hh : ⁅q h, j h⁆ = 0

/-- A vector operator transforms in the adjoint representation. -/
abbrev Covariant (q j : Triple A) := Coefficients q j j

theorem Coefficients.flip (t : Coefficients q j l) : Coefficients j q l := by
  constructor <;> rw [← lie_skew] <;>
    simp only [t.ee, t.ef, t.eh, t.fe, t.ff, t.fh, t.he, t.hf, t.hh, neg_neg, neg_zero]

abbrev Spin (q : Triple A) := Covariant q q

/-- Operators supported in disjoint intervals commute component by component. -/
def Apart (q p : Triple A) : Prop := ∀ a b, ⁅q a, p b⁆ = 0

theorem Apart.symm (t : Apart q p) : Apart p q :=
  fun a b => by rw [← lie_skew, t b a, neg_zero]

theorem Apart.mul (t : Apart q p) (a b : Axis) : q a * p b = p b * q a :=
  sub_eq_zero.mp (t a b)

theorem Apart.add (t : Apart q p) (u : Apart q l) : Apart q (p+l) :=
  fun a b => by rw [Pi.add_apply, lie_add, t a b, u a b, zero_add]

theorem prod_lie (a b c : A) : ⁅a*b,c⁆ = a * ⁅b,c⁆ + ⁅a,c⁆ * b := by
  simp only [Ring.lie_def]
  noncomm_ring

theorem lie_prod (a b c : A) : ⁅a,b*c⁆ = ⁅a,b⁆ * c + b * ⁅a,c⁆ := by
  simp only [Ring.lie_def]
  noncomm_ring

theorem covariant_zero (q : Triple A) : Covariant q 0 := by
  constructor <;> simp [Ring.lie_def]

theorem Covariant.add (x : Covariant q j) (y : Covariant q l) : Covariant q (j+l) := by
  constructor <;>
    simp only [Pi.add_apply, lie_add, x.ee, x.ef, x.eh, x.fe, x.ff, x.fh, x.he, x.hf, x.hh,
      y.ee, y.ef, y.eh, y.fe, y.ff, y.fh, y.he, y.hf, y.hh, two_mul] <;> abel

theorem Covariant.enlarge (x : Covariant q j) (t : Apart p j) : Covariant (q+p) j := by
  constructor <;>
    simp only [Pi.add_apply, add_lie, t _ _, add_zero, x.ee, x.ef, x.eh, x.fe, x.ff, x.fh, x.he, x.hf, x.hh]

theorem Covariant.union (x : Covariant q j) (y : Covariant p l)
    (a : Apart q l) (b : Apart j p) : Covariant (q+p) (j+l) :=
  (x.enlarge b.symm).add (by rw [add_comm q]; exact y.enlarge a)

/-- The cross term in the doubled level-one coproduct. -/
def twist (q p : Triple A) : Triple A
  | e => q h * p e - q e * p h
  | f => q f * p h - q h * p f
  | h => 2 * (q e * p f - q f * p e)

theorem Apart.twist (a : Apart j q) (b : Apart j p) : Apart j (twist q p) := by
  intro i k
  cases k <;> simp [Corrected.twist, two_mul, lie_sub, lie_prod, a _ _, b _ _, lie_add]

theorem Covariant.twist (x : Spin q) (y : Spin p) (a : Apart q p) :
    Covariant (q+p) (twist q p) := by
  constructor <;>
    simp only [Pi.add_apply, Corrected.twist, add_lie, lie_add, lie_sub, two_mul, lie_prod,
      a _ _, a.symm _ _, x.ee, x.ef, x.eh, x.fe, x.ff, x.fh, x.he, x.hf, x.hh,
      y.ee, y.ef, y.eh, y.fe, y.ff, y.fh, y.he, y.hf, y.hh] <;> noncomm_ring

def serre (q j : Triple A) : A :=
  ⁅⁅j e,j f⁆,j h⁆ - (q f * j e - j f * q e) * q h

def residual (q j : Triple A) : A :=
  ⁅⁅j e,j f⁆,j h⁆ - 4 * ((q f * j e - j f * q e) * q h)

theorem residual_double (q j : Triple A) : residual q (j+j) = 8 * serre q j := by
  simp only [residual, serre, Pi.add_apply, Ring.lie_def]
  noncomm_ring

end Kpz.Yangian.Corrected


