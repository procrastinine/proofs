import Kpz.Profile.ScatterFourExchange
import Kpz.Profile.ScatterPairCrossing
import Kpz.Profile.ScatterProductPair
import Kpz.Profile.WaveLagCross

/-!
# The paired exchange identity at a physical site

The braid calculation exchanges the four linear factors. The same
change of metric in the incoming and outgoing products gives the
corresponding local identity for the unitary paired gates.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.CurrentBound Kpz.LaxFamily
open scoped ComplexConjugate

namespace Kpz.Profile.Scatter

open Braid Cut

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d : ℕ} [NeZero d]

lemma Intertwines.change {K V W : Mat ι} {A B C D : Action ι d}
    (h : Intertwines V A B) (hk : IsUnit K) (he : W * K = K * V)
    (ha : Intertwines K A C) (hb : Intertwines K B D) :
    Intertwines W C D := by
  intro i j
  apply hk.mul_right_cancel
  rw [Matrix.mul_assoc, ← ha i j, ← Matrix.mul_assoc, he, Matrix.mul_assoc, h,
    ← Matrix.mul_assoc, hb, Matrix.mul_assoc, Matrix.mul_assoc, he]

lemma Intertwines.both {X Y : Action ι d} {A : Mat ι}
    (h : Intertwines A X Y) (B : Mat ι) :
    Intertwines (auxHom ι ι A * siteHom ι ι B) ((auxHom ι ι).mapMatrix X)
      ((auxHom ι ι).mapMatrix Y) :=
  (h.map _).trans (fun i j => (aux_site_comm (X i j) B).symm)

lemma Intertwines.other {X Y : Action ι d} {B : Mat ι}
    (h : Intertwines B X Y) (A : Mat ι) :
    Intertwines (auxHom ι ι A * siteHom ι ι B) ((siteHom ι ι).mapMatrix X)
      ((siteHom ι ι).mapMatrix Y) :=
  Intertwines.trans (fun i j => aux_site_comm A (Y i j)) (h.map _)

lemma upper_linear (u x : ℝ) (A : Mat ι) :
    upperPoint u x • 1 + Complex.I • A =
      Complex.I • (A + Braid.upper u x • 1) := by
  rw [upperPoint, Braid.upper, smul_add, smul_smul, mul_add, ← mul_assoc, mul_neg, Complex.I_mul_I]
  module

lemma lower_linear (u x : ℝ) (A : Mat ι) :
    conj (upperPoint u x) • 1 + Complex.I • A =
      Complex.I • (A + Braid.lower u x • 1) := by
  simp only [upperPoint, Braid.lower, map_add, map_mul, map_div₀, map_ofNat, Complex.conj_I,
    Complex.conj_ofReal, smul_add, smul_smul, mul_sub, ← mul_assoc, mul_neg, Complex.I_mul_I]
  module

namespace RectangleModule

variable {a s : ℕ} (R : RectangleModule ι d a s)
  (ha₀ : 1 ≤ a) (ha : a < d) (hs : 1 ≤ s) {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1)

def orderedTensor (u x : ℝ) :=
  -((pairDen (halfWidth a s) u x : ℂ)⁻¹) •
    two R.pairA R.pairB (Braid.upper u x) (Braid.lower u x)

lemma orderedTensor_eq (u x : ℝ) : flatten (R.orderedTensor u x) = R.pairProduct u x := by
  rw [orderedTensor, two, map_smul, map_mul, map_add, map_add, map_smul, map_smul, map_one,
    pairProduct, orderedGate, upper_linear, lower_linear, smul_mul_smul_comm,
    Complex.I_mul_I, neg_one_smul, neg_smul, smul_neg]

include hx in
lemma root_exchange (u : ℝ) :
    Intertwines (R.pairRoot ha₀ ha x) (R.orderedTensor u x) (flatten.symm (R.pairedGate u x)) := by
  apply flatten_intertwines
  rw [orderedTensor_eq, AlgEquiv.apply_symm_apply, pairRoot, R.stripMatrix_eq ha₀ ha (t := x) hx]
  exact R.pairedGate_similarity ha₀ ha hx u

include hx hy

lemma bare_crossing (u v : ℝ) :
    Intertwines (swapM * R.crossing ha₀ ha u v x y)
      ((front ι).mapMatrix (R.orderedTensor u x) * (back ι).mapMatrix (R.orderedTensor v y))
      ((back ι).mapMatrix (R.orderedTensor v y) * (front ι).mapMatrix (R.orderedTensor u x)) := by
  have h := crossing_action (R.adjacent₁ ha₀ ha) (R.adjacent₂ ha₀ ha) (R.adjacent₃ ha₀ ha)
    (near hx hy u v)
  rw [orderedTensor, orderedTensor, map_smul, map_smul, smul_mul_smul_comm,
    smul_mul_smul_comm, mul_comm (-((pairDen (halfWidth a s) v y : ℂ)⁻¹))]
  apply Intertwines.smul
  apply (restore _ _).trans
  rw [two_map, two_map, two_map, two_map]
  exact h

theorem local_crossing (u v : ℝ) :
    LocalExchange (R.pairedAsGate ha₀ ha hs u x hx.le) (R.pairedAsGate ha₀ ha hs v y hy.le)
      (R.crossingUnitary ha₀ ha u v x y) := by
  have h₁ := (R.root_exchange ha₀ ha hx u).both (R.pairRoot ha₀ ha y)
  have h₂ := (R.root_exchange ha₀ ha hy v).other (R.pairRoot ha₀ ha x)
  have h := ((R.bare_crossing ha₀ ha hx hy u v).change (R.crossRoot_unit ha₀ ha hx hy)
    (R.crossingUnitary_mul ha₀ ha hx hy u v) (h₁.product h₂) (h₂.product h₁)).flatten_eq
  rw [map_mul, map_mul] at h
  exact h

end RectangleModule

end Kpz.Profile.Scatter
