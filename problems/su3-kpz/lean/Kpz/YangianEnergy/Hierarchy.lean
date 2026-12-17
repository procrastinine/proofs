import Kpz.YangianEnergy.Contact

/-!
# The commuting hierarchy on a periodic chain

At each order n the sum of the local densities represents the
logarithmic derivative of the transfer matrix through that order.
Right cancellation at zero passes the commutation relations to
these coefficients. No common inverse of the transfer matrices is
needed, and the ring can have as few as n+2 sites.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Lax Kpz.CurrentBound Kpz.Rows Kpz.Rows.Finite Fin.NatCast
open scoped Matrix.Norms.Operator ContDiff

namespace Kpz.Yangian

namespace Periodic

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

lemma Same.sum {n : ℕ} {f g : ι → ℝ → Mat κ} (h : ∀ i, Same n (f i) (g i))
    (hf : ∀ i, Smooth (f i)) (hg : ∀ i, Smooth (g i)) :
    Same n (fun t => ∑ i, f i t) (fun t => ∑ i, g i t) := by
  intro k hk
  rw [iteratedDeriv_fun_sum (f := f) (fun i _ => smooth_at (hf i) k _),
    iteratedDeriv_fun_sum (f := g) (fun i _ => smooth_at (hg i) k _)]
  exact sum_congr rfl fun i _ => h i k hk

lemma Same.commute_log [DecidableEq ι] {n : ℕ} {T P : ℝ → Mat ι} {X : Mat ι}
    (h : Same n (deriv T) (fun u => P u * T u))
    (hT : Smooth T) (hP : Smooth P) (hu : IsUnit (T 0)) (hc : ∀ t, Commute X (T t)) :
    Commute X (iteratedDeriv n P 0) := by
  have hd (t : ℝ) : Commute X (deriv T t) := by
    have e := commute_iterated hT hc 1 t
    rw [iteratedDeriv_one] at e
    exact e
  let A := (adM X).restrictScalars ℝ
  have hs := smooth_linear A hP
  have hz : Same n (fun t => A (P t) * T t) (fun t => 0 * T t) := by
    refine Same.trans (Same.of_eq (g := fun t => A (P t * T t)) ?_)
      ((h.symm.linear (hP.mul hT) (smooth_deriv hT) A).trans (Same.of_eq ?_))
    · intro t
      change (X * P t - P t * X) * T t = X * (P t * T t) - P t * T t * X
      rw [sub_mul, mul_assoc, mul_assoc, (hc t).eq, mul_assoc]
    · intro t
      rw [zero_mul]
      exact ad_eq_zero (hd t).eq
  have e := (hz.cancel_right hs contDiff_const hT hu) n le_rfl
  rw [iterated_linear A hP, iteratedDeriv_const] at e
  exact sub_eq_zero.mp (e.trans (by simp))

lemma skew_deriv {f : ℝ → Mat ι} (hf : Smooth f) (he : ∀ t, (f t)ᴴ = -(f t)) (n : ℕ) :
    (Complex.I • iteratedDeriv n f 0)ᴴ = Complex.I • iteratedDeriv n f 0 := by
  rw [conjTranspose_smul, ← iterated_star hf, funext he, iteratedDeriv_fun_neg,
    Complex.star_def, Complex.conj_I, neg_smul, smul_neg, neg_neg]

end Periodic

namespace RationalSquare

open Periodic

variable {N d L : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} (Q : RationalSquare V)

variable [NeZero L]

def generator (L : ℕ) [NeZero L] (n : ℕ) (t : ℝ) : ChainOp d L :=
  ∑ i : Fin L, Q.density i n t

def densityAt (n : ℕ) (i : Fin L) : ChainOp d L :=
  Complex.I • iteratedDeriv n (Q.density i n) 0

def chargeAt (L : ℕ) [NeZero L] (n : ℕ) : ChainOp d L :=
  ∑ i : Fin L, Q.densityAt n i

lemma smooth_generator (n : ℕ) : Smooth (Q.generator L n) :=
  ContDiff.sum (f := fun i t => Q.density i n t) fun i _ => Q.smooth_density i n

lemma chargeAt_eq (n : ℕ) :
    Q.chargeAt L n = Complex.I • iteratedDeriv n (Q.generator L n) 0 := by
  unfold chargeAt densityAt generator
  rw [iteratedDeriv_fun_sum (f := fun i t => Q.density i n t)
    (fun i _ => smooth_at (Q.smooth_density i n) n _), Finset.smul_sum]

theorem local_densityAt (i : Fin L) (n : ℕ) : Local i (n+2) (Q.densityAt n i) :=
  fun X hx => (commute_iterated (Q.smooth_density i n)
    (fun t => Q.local_density i n t X hx) n 0).smul_right _

variable [NeZero d]

theorem densityAt_herm (n : ℕ) (i : Fin L) : (Q.densityAt n i)ᴴ = Q.densityAt n i :=
  skew_deriv (Q.smooth_density i n) (Q.density_skew i n) n

theorem chargeAt_herm (n : ℕ) : (Q.chargeAt L n)ᴴ = Q.chargeAt L n := by
  simp only [chargeAt, conjTranspose_sum, Q.densityAt_herm]

theorem local_log {n : ℕ} (hn : n+2 ≤ L) :
    Same n (deriv (Q.transfer L)) (fun t => Q.generator L n t * Q.transfer L t) := by
  rw [Q.deriv_transfer]
  have h := Same.sum (f := Q.term) (g := fun i t => Q.density i n t * Q.transfer L t)
    (fun i => Q.local_insertion i hn) Q.smooth_term
    (fun i => (Q.smooth_density i n).mul (Q.smooth_transfer L))
  exact h.trans (Same.of_eq fun _ => (Finset.sum_mul ..).symm)

theorem commute_chargeAt {n : ℕ} (hn : n+2 ≤ L) {X : ChainOp d L}
    (hc : ∀ t, Commute X (Q.transfer L t)) : Commute X (Q.chargeAt L n) := by
  rw [Q.chargeAt_eq]
  exact ((Q.local_log hn).commute_log (Q.smooth_transfer L) (Q.smooth_generator n)
    Q.transfer_unit hc).smul_right _

theorem chargeAt_transfer {n : ℕ} (hn : n+2 ≤ L) (u : ℝ) :
    Commute (Q.chargeAt L n) (Q.transfer L u) :=
  (Q.commute_chargeAt hn (Q.transfer_commute L u)).symm

theorem hierarchy_commute {m n : ℕ} (hm : m+2 ≤ L) (hn : n+2 ≤ L) :
    Commute (Q.chargeAt L m) (Q.chargeAt L n) :=
  Q.commute_chargeAt hn (Q.chargeAt_transfer hm)

end RationalSquare

end Kpz.Yangian
