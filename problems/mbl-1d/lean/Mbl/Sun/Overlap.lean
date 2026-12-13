module

public import Mbl.Sun.Projection
public import Mbl.Sun.Tail

/-!
# Energy overlap of a single spin

The overlap of the tracked spin with the total Hamiltonian equals its
own field at every volume. The other longitudinal fields have zero
overlap and the spin-reversing terms drop out by conjugation.
-/

@[expose] public section

noncomputable section

namespace Mbl.Sun

open Matrix Complex Mbl.Memory
open scoped Matrix.Norms.L2Operator Kronecker

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma pair_extend (X Y : Matrix ι ι ℂ) :
    tracePair (extend X) (extend Y) = tracePair X Y := by
  rw [tracePair, extend_star, ← extend_mul, extend, trace_kronecker, tracePair]
  simp only [trace_one, Fintype.card_prod, Fintype.card_bool, Nat.cast_mul,
    Nat.cast_ofNat, mul_re, re_ofNat, im_ofNat, mul_zero, sub_zero]
  ring

lemma pair_spin (X : Matrix ι ι ℂ) :
    tracePair (extend X) (spin ι) = 0 := by
  rw [tracePair, extend_star, trace, Fintype.sum_prod_type]
  simp [diag_apply, spin, realDiag, mul_diagonal, extend, kroneckerMap_apply, polarity]

lemma pair_reversing (A : Matrix (ι × Bool) (ι × Bool) ℂ)
    (hA : Commute (spin ι) A)
    {W : Matrix (ι × Bool) (ι × Bool) ℂ} (hW : Reverses W) : tracePair A W = 0 := by
  have hs : spin ι * star A = star A * spin ι := by
    have hh := congrArg star hA.eq
    rw [star_mul, star_mul, spin_hermitian.isSelfAdjoint.star_eq] at hh
    exact hh.symm
  have he : trace (star A * W) = -trace (star A * W) := by
    calc
      _ = trace (spin ι * spin ι * (star A * W)) := by rw [spin_square, one_mul]
      _ = trace ((spin ι * (star A * W)) * spin ι) := by
        rw [Matrix.mul_assoc (spin ι), trace_mul_comm]
      _ = _ := by
        rw [← Matrix.mul_assoc (spin ι) (star A), hs, Matrix.mul_assoc (star A),
          hW.anticommute, mul_neg, neg_mul, Matrix.mul_assoc (star A),
          Matrix.mul_assoc W, spin_square, mul_one, trace_neg]
  have hr := congrArg Complex.re he
  simp only [neg_re] at hr
  rw [tracePair, show (trace (star A * W)).re = 0 by linarith, zero_div]

lemma pair_grow (X H : Matrix ι ι ℂ) {W : Matrix (ι × Bool) (ι × Bool) ℂ}
    (hW : Reverses W) (h : ℝ) :
    tracePair (extend X) (grow H W h) = tracePair X H := by
  rw [grow, pair_add, pair_add, pair_extend, pair_reversing _ (spin_commute X) hW,
    pair_real, pair_spin, mul_zero, add_zero, add_zero]

lemma pair_first [Nonempty ι] (H : Matrix ι ι ℂ) {W : Matrix (ι × Bool) (ι × Bool) ℂ}
    (hW : Reverses W) (h : ℝ) : tracePair (spin ι) (grow H W h) = h := by
  have he : tracePair (spin ι) (spin ι) = 1 := hsSq_sign spin_hermitian spin_square
  rw [grow, pair_add, pair_add, tracePair_comm _ (extend H), pair_spin,
    pair_reversing _ (Commute.refl _) hW, pair_real, he]
  ring

namespace Sequence.Chain

variable {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] (C : Chain κ)

theorem energy_overlap (ω : ℕ → ℝ) (n : ℕ) :
    tracePair (C.run n).Z ((C.run n).H (take n ω)) = ω 0 := by
  induction n with
  | zero => exact pair_first C.H C.start (ω 0)
  | succ n ih =>
    exact (pair_grow (C.run n).Z ((C.run n).H (take n ω))
      (C.reversing n (take n ω)) (ω (n+1))).trans ih

theorem later_orthogonal {k n : ℕ} (hk : k < n) :
    tracePair (C.run n).Z (C.follow k n).Z = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = k
    · subst n
      rw [C.follow_Z_new]
      exact pair_spin (C.run k).Z
    have hl : k < n := by omega
    rw [C.follow_Z_old hl]
    exact (pair_extend _ _).trans (ih hl)

end Sequence.Chain

end Mbl.Sun
