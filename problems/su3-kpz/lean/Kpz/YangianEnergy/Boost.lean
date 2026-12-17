import Kpz.YangianEnergy.Range

/-!
# A local boost identity on rings

If a charge B moves the bond densities by a discrete divergence,
write D for its flux. The commutator of the Hamiltonian with D
and the action of B on the energy current have the same discrete
derivative. Their difference is therefore independent of the site.
On a sufficiently long ring, locality makes that constant commute
with every bond. Trace orthogonality then forces it to vanish.

This argument uses no position operator and introduces no cut in
the periodic chain.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped ComplexOrder

namespace Kpz.Yangian.Periodic

variable {L : ℕ} [NeZero L] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A D : Fin L → Mat ι} {B : Mat ι} {r : ℕ}

/-- D is a local flux for the action of B on the bonds A. -/
structure Boost (A : Fin L → Mat ι) (B : Mat ι) (D : Fin L → Mat ι) (r : ℕ) : Prop where
  motion : ∀ i, adM (A i) B = D i - D (i+1)
  band : Band A D r

namespace Boost

variable (hb : Boost A B D r)

theorem conserved (hb : Boost A B D r) : Commute (∑ i, A i) B := by
  apply sub_eq_zero.mp
  rw [← ad_apply, ad_skew, map_sum]
  have hs : ∑ i, D (i+1) = ∑ i, D i := Equiv.sum_comp (Equiv.addRight 1) _
  have he (i) : adM B (A i) = -(D i - D (i+1)) := by rw [ad_skew, hb.motion]
  simp only [he, Finset.sum_neg_distrib, Finset.sum_sub_distrib, hs, sub_self, neg_zero]

/-- Weighted commutators compute the flux paired with a discrete
gradient. This remains exact at the seam of the ring. -/
theorem weighted (hb : Boost A B D r) (f : Fin L → ℂ) :
    adM (∑ i, f i • A i) B = ∑ i, (f i - f (i-1)) • D i := by
  have hs : ∑ i, f i • D (i+1) = ∑ i, f (i-1) • D i := by
    refine Fintype.sum_equiv (Equiv.addRight 1) _ _ fun i => ?_
    change _ = f (i+1-1) • D (i+1)
    rw [add_sub_cancel_right]
  have he (i) : adM B (A i) = -(D i - D (i+1)) := by rw [ad_skew, hb.motion]
  rw [ad_skew, map_sum]
  simp only [map_smul, he, smul_neg, Finset.sum_neg_distrib, neg_neg, smul_sub, sub_smul,
    Finset.sum_sub_distrib, hs]

private def error (A D : Fin L → Mat ι) (B : Mat ι) (i : Fin L) :=
  adM (∑ j, A j) (D i) - adM (bracket A i) B

include hb

private lemma error_constant
    (he : ∀ i, adM (∑ j, A j) (A i) = bracket A i - bracket A (i+1)) (i : Fin L) :
    error A D B i = error A D B (i+1) := by
  have h := ad_bracket (∑ j, A j) (A i) B
  rw [ad_eq_zero hb.conserved.eq, map_zero, sub_zero, hb.motion, map_sub, he, ad_skew,
    map_sub, ad_skew B, ad_skew B] at h
  unfold error
  linear_combination (norm := abel) -h

private lemma error_local (ha : Band A A 1)
    (he : ∀ i, adM (∑ j, A j) (A i) = bracket A i - bracket A (i+1)) :
    Band A (error A D B) (r+2) := by
  intro i j hs
  have hc {m n : Fin L} (h : Apart (r+1) m n) : Commute (bracket A m) (D n) :=
    ((hb.band h.prev).mul_left (hb.band h.base)).sub_left
      ((hb.band h.base).mul_left (hb.band h.prev))
  have h₀ := hb.band hs.base.base
  have h₁ : Commute (adM (A i) (∑ k, A k)) (D j) := by
    rw [ad_skew, he i, neg_sub]
    exact (hc hs.next).sub_left (hc hs.base)
  have h₂ : Commute (A i) (adM (∑ k, A k) (D j)) := by
    have h := ad_bracket (A i) (∑ k, A k) (D j)
    rw [ad_eq_zero h₀.eq, map_zero, sub_zero, ad_eq_zero h₁.eq] at h
    exact sub_eq_zero.mp h.symm
  have h₃ : Commute (A i) (bracket A j) := ha.bracket (hs.mono (by omega))
  have h₄ : Commute (bracket A j) (adM (A i) B) := by
    rw [hb.motion]
    exact (hc hs.base.symm).sub_right (hc hs.next.symm)
  refine h₂.sub_right ?_
  apply sub_eq_zero.mp
  rw [← ad_apply, ad_comm h₃.eq, ad_eq_zero h₄.eq]

omit [NeZero L] hb in
private lemma trace_commutator {X K T : Mat ι} (h : Commute X K) :
    trace (X * adM K T) = 0 := by
  rw [ad_apply, mul_sub, trace_sub, ← mul_assoc, h.eq, mul_assoc,
    trace_mul_comm K, mul_assoc, sub_self]

/-- The local boost relation includes the precise finite-size requirement. -/
theorem exchange (hl : 2*(r+2)+1 < L) (ha : Band A A 1) (hh : ∀ i, (A i)ᴴ = A i)
    (he : ∀ i, adM (∑ j, A j) (A i) = bracket A i - bracket A (i+1)) (i : Fin L) :
    adM (∑ j, A j) (D i) = adM (bracket A i) B := by
  have hall := (hb.error_local ha he).constant_commutes hl (hb.error_constant he)
  have hc (j) : Commute (error A D B i)ᴴ (A j) := by
    have h := congrArg Matrix.conjTranspose (hall j i).eq
    rw [conjTranspose_mul, conjTranspose_mul, hh] at h
    exact h
  have hsum := Commute.sum_right univ A _ (fun j _ => hc j)
  have hk : Commute (error A D B i)ᴴ (bracket A i) :=
    commute_ad (hc _).eq (hc _).eq
  apply sub_eq_zero.mp
  change error A D B i = 0
  rw [← trace_conjTranspose_mul_self_eq_zero_iff]
  conv_lhs => rhs; rhs; unfold error
  rw [mul_sub, trace_sub, trace_commutator hsum, trace_commutator hk, sub_zero]

theorem sum_exchange (hl : 2*(r+2)+1 < L) (ha : Band A A 1) (hh : ∀ i, (A i)ᴴ = A i)
    (he : ∀ i, adM (∑ j, A j) (A i) = bracket A i - bracket A (i+1)) :
    adM (∑ j, A j) (∑ i, D i) = adM (∑ i, bracket A i) B := by
  rw [map_sum, ad_skew (∑ i, bracket A i), map_sum, ← Finset.sum_neg_distrib]
  exact sum_congr rfl fun i _ => (hb.exchange hl ha hh he i).trans (ad_skew _ _)

end Boost

end Kpz.Yangian.Periodic
