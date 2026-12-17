import Kpz.YangianCorrected.RankOne

/-!
# Coproduct of the rank-one Serre relation

The defect of the cubic relation is additive under the coproduct. We
keep the two factors in a common ring. All that is needed from support
on different factors is pairwise commutativity.
-/

noncomputable section
namespace Kpz.Yangian.Corrected

attribute [local instance 100] LieRing.ofAssociativeRing
open Axis
variable {A : Type*} [Ring A] {q p j l : Triple A}

namespace Coproduct

def coupling (q p : Triple A) : A := 2 * (q e * p f + q f * p e) + q h * p h

def skew (q p : Triple A) : A := q e * p f - q f * p e

def weight (q j : Triple A) : A := q f * j e - j f * q e

theorem twist_bracket (x : Spin q) (y : Spin p) (a : Apart q p) :
    ⁅twist q p e, twist q p f⁆ = -(coupling q p * (q h+p h)) := by
  simp only [twist, coupling, lie_sub, lie_prod, sub_lie, prod_lie, a _ _, a.symm _ _,
    x.hf, x.ef, x.hh, x.eh, y.eh, y.hh, y.ef, y.hf]
  linear_combination (norm := (simp only [Ring.lie_def]; noncomm_ring))
    -q h * a h h - 2*q f * a h e - 2*q e * y.hf - 2*x.he * p f - 2*q e * a h f

theorem mixed (x : Covariant q j) (y : Covariant p l)
    (b : Apart j p) (c : Apart q l) :
    ⁅j e+l e, twist q p f⁆ + ⁅twist q p e, j f+l f⁆ =
      2 * (skew j p - skew l q) := by
  simp only [twist, skew, add_lie, lie_add, lie_sub, sub_lie, prod_lie, lie_prod, b _ _,
    b.symm _ _, c _ _, c.symm _ _, x.flip.ef, x.flip.eh, y.flip.eh, y.flip.ef,
    x.hf, x.ef, y.ef, y.hf, c.mul, two_mul, mul_add, add_mul, mul_neg, neg_mul]
  noncomm_ring

theorem first (x : Spin q) (y : Spin p) (u : Covariant q j) (v : Covariant p l)
    (a : Apart q p) (b : Apart j p) (c : Apart q l) (d : Apart j l) :
    ⁅j e+l e+twist q p e, j f+l f+twist q p f⁆ =
      ⁅j e,j f⁆ + ⁅l e,l f⁆ + 2 * (skew j p - skew l q) -
        coupling q p * (q h+p h) := by
  rw [add_lie, lie_add, lie_add (twist q p e) _ (twist q p f), twist_bracket x y a,
    ← add_assoc, add_assoc ⁅j e+l e,j f+l f⁆, mixed u v b c,
    add_lie, lie_add, lie_add, d _ _, d.symm _ _]
  abel

theorem separated_lie (a : Apart q p) (i k r : Axis) : ⁅⁅q i,q k⁆, p r⁆ = 0 := by
  rw [lie_lie, a _ _, a _ _, lie_zero, lie_zero, sub_self]

theorem separated_mul (a : Apart q p) (i k r : Axis) :
    ⁅q i,q k⁆ * p r = p r * ⁅q i,q k⁆ :=
  sub_eq_zero.mp (separated_lie a i k r)

theorem quadratic (x : Covariant q j) (y : Covariant p l)
    (b : Apart j p) (c : Apart q l) (d : Apart j l) :
    ⁅⁅j e,j f⁆ + ⁅l e,l f⁆, twist q p h⁆ +
      ⁅2 * (skew j p - skew l q), j h+l h⁆ = 0 := by
  simp only [twist, skew, two_mul, add_lie, lie_add, lie_sub, sub_lie, lie_prod, prod_lie,
    lie_lie, x.flip.fe, x.flip.ee, x.flip.ff, x.flip.ef, y.flip.fe, y.flip.ee, y.flip.ff,
    y.flip.ef, x.eh, x.fh, y.eh, y.fh, lie_neg, lie_zero,
    b _ _, b.symm _ _, c _ _, c.symm _ _, d _ _, d.symm _ _,
    mul_add, mul_neg, d.symm.mul, separated_mul c.symm]
  noncomm_ring

theorem zeroth (d : Apart j l) :
    ⁅⁅j e,j f⁆ + ⁅l e,l f⁆, j h+l h⁆ = ⁅⁅j e,j f⁆,j h⁆ + ⁅⁅l e,l f⁆,l h⁆ := by
  rw [add_lie, lie_add, lie_add, separated_lie d, separated_lie d.symm, add_zero, zero_add]


theorem central_bracket (x : Covariant q j) (y : Covariant p l)
    (b : Apart j p) (c : Apart q l) :
    ⁅coupling q p * (q h+p h), j h+l h⁆ = -(4 * (skew j p + skew l q) * (q h+p h)) := by
  rw [prod_lie, add_lie (q h), lie_add (q h), lie_add (p h),
    x.hh, y.hh, c _ _, b.symm _ _]
  simp only [coupling, skew, lie_add, two_mul, add_lie, prod_lie,
    x.eh, x.fh, y.eh, y.fh, x.hh, y.hh, b.symm _ _, c _ _,
    mul_add, mul_neg, c.mul]
  noncomm_ring

theorem skew_bracket (x : Covariant q j) (y : Spin p)
    (a : Apart q p) (b : Apart j p) :
    ⁅skew j p, skew q p⁆ = weight q j * p h := by
  simp only [skew, weight, lie_sub, sub_lie, lie_prod, prod_lie, b _ _, a.symm _ _,
    x.flip.ef, x.flip.ee, x.flip.fe, x.flip.ff, y.fe, y.ef, y.ff, y.ee]
  linear_combination (norm := (simp only [Ring.lie_def]; noncomm_ring))
    j h * y.ef - x.ef * p h

theorem skew_flip (a : Apart q p) : skew q p = -skew p q := by
  rw [skew, skew, a.mul, a.mul f, neg_sub]

theorem linear_bracket (x : Spin q) (y : Spin p) (u : Covariant q j) (v : Covariant p l)
    (a : Apart q p) (b : Apart j p) (c : Apart q l) :
    ⁅2 * (skew j p - skew l q), twist q p h⁆ = 4 * (weight q j * p h + weight p l * q h) := by
  change ⁅_, 2 * skew q p⁆ = _
  have rev : ⁅skew l q, skew q p⁆ = -(weight p l * q h) := by
    rw [skew_flip a, lie_neg, skew_bracket v x a.symm c.symm]
  simp only [two_mul, add_lie, lie_add, sub_lie, rev, skew_bracket u y a b]
  noncomm_ring

theorem weight_union (b : Apart j p) (c : Apart q l) :
    weight (q+p) (j+l) = weight q j + weight p l + (skew j p + skew l q) := by
  simp only [weight, skew, Pi.add_apply, add_mul, mul_add, b.mul e, c.mul]
  noncomm_ring


theorem skew_coupling (x : Spin q) (y : Spin p) (a : Apart q p) :
    ⁅skew q p, coupling q p⁆ = 2 * weight (q+p) (twist q p) := by
  have d : ⁅p e, coupling q p⁆ = -(2 * twist q p e) ∧
      ⁅p f, coupling q p⁆ = -(2 * twist q p f) ∧
      ⁅p h, coupling q p⁆ = -(4 * skew q p) ∧
      ⁅q e+p e, coupling q p⁆ = 0 ∧ ⁅q f+p f, coupling q p⁆ = 0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [coupling, twist, skew, two_mul, lie_add, add_lie, lie_prod, a _ _, a.symm _ _,
        x.ee, x.ef, x.eh, x.fe, x.ff, x.fh, y.ee, y.ef, y.eh, y.fe, y.ff, y.fh, y.he, y.hf, y.hh] <;> noncomm_ring
  obtain ⟨he,hf,hh,he',hf'⟩ := d
  have hw : skew q p = (q e+p e) * p f - (q f+p f) * p e - p h := by
    unfold skew
    linear_combination (norm := (simp only [Ring.lie_def]; noncomm_ring)) -y.ef
  have ht : ⁅q e+p e, twist q p f⁆ = 2 * skew q p := (Covariant.twist x y a).ef
  rw [hw, sub_lie, sub_lie, prod_lie, prod_lie, he, hf, hh, he', hf']
  simp only [weight, Pi.add_apply]
  linear_combination (norm := (simp only [Ring.lie_def]; noncomm_ring)) -2 * ht

theorem pure_bracket (x : Spin q) (y : Spin p) (a : Apart q p) :
    ⁅coupling q p * (q h+p h), twist q p h⁆ =
      -(4 * weight (q+p) (twist q p) * (q h+p h)) := by
  rw [prod_lie, show ⁅q h+p h, twist q p h⁆ = 0 from (Covariant.twist x y a).hh,
    mul_zero, zero_add, ← lie_skew]
  change -⁅2 * skew q p, coupling q p⁆ * _ = _
  rw [two_mul, add_lie, skew_coupling x y a]
  noncomm_ring


theorem weight_add (q j l : Triple A) : weight q (j+l) = weight q j + weight q l := by
  simp only [weight, Pi.add_apply]
  noncomm_ring

theorem residual_form (q j : Triple A) :
    residual q j = ⁅⁅j e,j f⁆,j h⁆ - 4 * (weight q j * q h) := rfl


end Coproduct

open Coproduct in
/-- At an uncorrected cut the rank-one Serre defect splits exactly into
the sum of the defects on the two sides. -/
theorem residual_union (x : Spin q) (y : Spin p) (u : Covariant q j) (v : Covariant p l)
    (a : Apart q p) (b : Apart j p) (c : Apart q l) (d : Apart j l) :
    residual (q+p) (j+l+twist q p) = residual q j + residual p l := by
  simp only [residual_form, Pi.add_apply, weight_add (q+p) (j+l), weight_union b c]
  rw [first x y u v a b c d, sub_lie, add_lie, lie_add,
    lie_add (2 * _), lie_add (coupling q p * _), zeroth d,
    central_bracket u v b c, linear_bracket x y u v a b c, pure_bracket x y a]
  linear_combination (norm := noncomm_ring) quadratic u v b c d


end Kpz.Yangian.Corrected

