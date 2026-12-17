import Kpz.Yangian.CasimirDual

/-!
# Reducing the second leg of an invariant pair by spin-word length

Suppose a two-site operator commutes with the simultaneous spins
and all oriented pairs. Pair it against an arbitrary matrix on the
first site and a word of spins on the second. Once all shorter words
have vanished in this pairing, the letters can be permuted freely
because their brackets are linear combinations of single letters.

The oriented-pair relation then allows a sum over differentiated
letters to be replaced by zero. By invariance this sum is precisely
the pairing against the adjoint Casimir on the first site.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Kronecker

namespace Kpz.Yangian

variable {N d n : ℕ} {G : LieAlg N} {V : Rep G (Fin d)} {h : Two d}

def VanishesBelow (V : Rep G (Fin d)) (h : Two d) (n : ℕ) : Prop :=
  ∀ w : List (Fin N), w.length < n → ∀ U : One d, probe h U (spinWord V w) = 0

lemma VanishesBelow.bracket (hl : VanishesBelow V h n) (U : One d)
    (r s : List (Fin N)) (a b : Fin N) (hlen : r.length + s.length + 1 < n) :
    probe h U (spinWord V r * (adM (V.T a) (V.T b) * spinWord V s)) = 0 := by
  rw [ad_apply, V.comm, smul_mul_assoc, mul_smul_comm, map_smul,
    Finset.sum_mul, Finset.mul_sum, map_sum]
  refine (congrArg _ (Finset.sum_eq_zero (fun c _ => ?_))).trans (smul_zero _)
  rw [smul_mul_assoc, mul_smul_comm, map_smul]
  have he := hl (r ++ c :: s) (by simp; omega) U
  rw [spinWord_append, spinWord_cons] at he
  rw [he, smul_zero]

lemma VanishesBelow.move (hl : VanishesBelow V h n) (U : One d)
    (r s t : List (Fin N)) (a : Fin N) (hlen : r.length + s.length + t.length < n) :
    probe h U (spinWord V r * (V.T a * (spinWord V s * spinWord V t))) =
    probe h U (spinWord V r * (spinWord V s * (V.T a * spinWord V t))) := by
  induction s generalizing r with
  | nil => simp
  | cons b s ih =>
    have e := hl.bracket U r (s ++ t) a b (by simp at *; omega)
    rw [ad_apply, spinWord_append, sub_mul, mul_sub, map_sub, sub_eq_zero,
      mul_assoc (V.T a), mul_assoc (V.T b)] at e
    have e' := ih (r ++ [b]) (by simp at *; omega)
    rw [spinWord_append, spinWord_single, mul_assoc, mul_assoc] at e'
    simp only [spinWord_cons, mul_assoc]
    exact e.trans e'

lemma VanishesBelow.move_bracket (hl : VanishesBelow V h n) (U : One d)
    (s t : List (Fin N)) (a b : Fin N) (hlen : s.length + t.length < n) :
    probe h U (spinWord V s * (adM (V.T a) (V.T b) * spinWord V t)) =
    probe h U (adM (V.T a) (V.T b) * spinWord V (s ++ t)) := by
  rw [ad_apply, V.comm, spinWord_append]
  simp only [smul_mul_assoc, mul_smul_comm, map_smul, Finset.sum_mul, Finset.mul_sum, map_sum]
  apply congrArg (fun z : ℂ => Complex.I • z)
  refine Finset.sum_congr rfl fun c _ => ?_
  have e := hl.move U [] s t c (by simpa using hlen)
  rw [spinWord_nil, one_mul, one_mul] at e
  rw [e]

lemma ad_pair_kron (A B U W : One d) :
    adM (A ⊗ₖ B) (U ⊗ₖ W) =
      adM A U ⊗ₖ (B * W) + (U * A) ⊗ₖ adM B W := by
  simp only [ad_apply, ← mul_kronecker_mul, sub_kron, kron_sub]
  abel

lemma Invariant.probe_bracket (hi : Invariant V h) (a b : Fin N) (U W : One d) :
    probe h U (adM (adM (V.T a) (V.T b)) W) =
    probe h (adM (V.T b) (adM (V.T a) U)) W -
    probe h (adM (V.T a) (adM (V.T b) U)) W := by
  rw [ad_bracket, map_sub, hi.probe_ad, hi.probe_ad, hi.probe_ad, hi.probe_ad, neg_neg, neg_neg]

lemma VanishesBelow.front (hl : VanishesBelow V h n) (hi : Invariant V h)
    (hc : ∀ a, adM h (oriented V (V.T a)) = 0)
    (U : One d) (a : Fin N) (w : List (Fin N)) (hw : w.length < n) :
    ∑ b, probe h (adM (V.T b) U) (adM (V.T b) (V.T a) * spinWord V w) = 0 := by
  have he := trace_ad_zero (sub_eq_zero.mp (hc a)) (U ⊗ₖ spinWord V w)
  rw [oriented_alternate] at he
  have hf (A : Fin N → Two d) (B : Two d) :
      adM (-∑ b, A b) B = -∑ b, adM (A b) B := by
    simp only [ad_apply, mul_neg, neg_mul, Finset.sum_mul, Finset.mul_sum,
      Finset.sum_sub_distrib, neg_sub]
    abel
  rw [hf, mul_neg, trace_neg, neg_eq_zero, Finset.mul_sum, trace_sum] at he
  simp only [ad_pair_kron, mul_add, trace_add, ← probe_apply, hi.probe_bracket, hl w hw,
    sub_zero, add_zero] at he
  exact he
lemma VanishesBelow.deriv (hl : VanishesBelow V h n) (hi : Invariant V h)
    (hc : ∀ a, adM h (oriented V (V.T a)) = 0)
    (U : One d) (r w : List (Fin N)) (hw : r.length + w.length ≤ n) :
    ∑ b, probe h (adM (V.T b) U) (spinWord V r * adM (V.T b) (spinWord V w)) = 0 := by
  induction w generalizing r with
  | nil => simp [ad_apply]
  | cons a w ih =>
    have hw' : r.length + w.length < n := by simp at hw; omega
    simp only [spinWord_cons, ad_mul, mul_add, map_add, Finset.sum_add_distrib]
    have he := hl.front hi hc U a (r ++ w) (by simpa using hw')
    have he' := ih (r ++ [a]) (by simp; omega)
    simp only [spinWord_append, spinWord_single, mul_assoc] at he'
    simp only [hl.move_bracket _ r w _ _ hw', he, zero_add]
    exact he'

lemma VanishesBelow.cas (hl : VanishesBelow V h n) (hi : Invariant V h)
    (hc : ∀ a, adM h (oriented V (V.T a)) = 0)
    (U : One d) (w : List (Fin N)) (hw : w.length ≤ n) :
    probe h (V.cas U) (spinWord V w) = 0 := by
  have he := hl.deriv hi hc U [] w (by simpa)
  simp only [spinWord_nil, one_mul, hi.probe_ad, Finset.sum_neg_distrib, neg_eq_zero] at he
  rw [Rep.cas, map_sum, LinearMap.sum_apply]
  exact he

theorem Invariant.zero_of_comm_oriented (hi : Invariant V h)
    (hc : ∀ a, adM h (oriented V (V.T a)) = 0) (hz : trace h = 0) : h = 0 := by
  have hh : ∀ n : ℕ, VanishesBelow V h n := by
    intro n
    induction n with
    | zero => intro w hw; omega
    | succ n ih =>
      intro w hw U
      exact dual_zero_of_cas V ((probe h).flip (spinWord V w))
        (hi.probe_one hz _) (fun M => ih.cas hi hc M w (by omega)) U
  exact eq_zero_of_probe fun U =>
    spinWords_ext V (fun w => hh (w.length + 1) w (by omega) U)

/-- The simultaneous spins and the oriented pairs have scalar
joint commutant, even on sites where no bond passes the nonzero test. -/
theorem Invariant.scalar_of_comm_oriented (hi : Invariant V h)
    (hc : ∀ a, adM h (oriented V (V.T a)) = 0) : ∃ z : ℂ, h = z • 1 := by
  cases isEmpty_or_nonempty (Fin d) with
  | inl he => exact ⟨0, Subsingleton.elim _ _⟩
  | inr he =>
    refine ⟨ntr h, sub_eq_zero.mp ?_⟩
    have hs : Invariant V (ntr h • 1) := fun a => by
      rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    apply (hi.sub hs).zero_of_comm_oriented
    · intro a
      have hca := hc a
      rw [ad_apply, sub_eq_zero] at hca
      rw [ad_apply, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        hca, sub_self]
    · rw [trace_sub, trace_smul, smul_eq_mul, trace_one, ntr]
      have hpos : (Fintype.card (Fin d × Fin d) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp
      ring

end Kpz.Yangian
