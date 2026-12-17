import Kpz.Yangian.Coincident

/-!
# Passing two physical spins in succession

For a pair of gates on legs 12 and 13, track the same rapidity
through both crossings. The test on the physical bond gives the
commutator with the ordered spin before and after the two crossings.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.CurrentBound
open scoped Kronecker

namespace Kpz.Yangian

variable {N d : ℕ} {G : LieAlg N} {ι : Type*}
    [Fintype ι] [DecidableEq ι] {A : Rep G ι} {V : Rep G (Fin d)}

namespace Coincident

variable (A V)

section Passage

variable {A V} {L R : PairM ι (Fin d)} {u v w : ℝ}

/-- Moving past the pair changes only the sign of the crossing terms. -/
theorem passage (h₁₂ : GateAt A V (u-v) L) (h₁₃ : GateAt A V (u-w) R) (a : Fin N) :
    let P := emb13 (κ := Fin d) R * emb12 L
    let J := spinLinear A V V u v w a
    Commute P (spinTotal A V V a) ∧ P * (J + before A V a) = (J + after A V a) * P := by
  have hl := h₁₂.lift (emb12Hom ι (Fin d) (Fin d)) (lift₁₂_left A) (lift₁₂_right V)
    (spectator₁₂ V L) w a
  have hr := h₁₃.lift (emb13Hom ι (Fin d) (Fin d)) (lift₁₃_left A) (lift₁₃_right V)
    (spectator₁₃ V R) v a
  rw [add_right_comm, add_right_comm ((u : ℂ) • _), flip₃₂, ← sub_eq_add_neg] at hr
  refine ⟨hr.total.mul_left hl.total, ?_⟩
  have twice {L R S J X Y Z : TripleM ι (Fin d) (Fin d)}
      (h : Step L S J X (Y+Z)) (g : Step R S J Y (X-Z)) :
      (R * L) * (J + (X+Y+Z)) = (J + (-(X+Y)+Z)) * (R * L) := by
    rw [mul_assoc, show J+(X+Y+Z) = J+X+(Y+Z) by abel, h.plus,
      show J-X+(Y+Z) = J+Y-(X-Z) by abel, ← mul_assoc, g.minus,
      show J-Y-(X-Z) = J+(-(X+Y)+Z) by abel, mul_assoc]
  exact twice hl hr

end Passage

omit [Fintype ι] in
lemma lift_bond (h : Two d) : (emb23 h : TripleM ι (Fin d) (Fin d)) = (1 : Mat ι) ⊗ₖ h := by
  ext ⟨a,i,j⟩ ⟨b,l,m⟩
  simp only [emb23_apply, kronecker_apply, Matrix.one_apply]

theorem bond_total {h : Two d} (hi : Invariant V h) (a : Fin N) :
    Commute (emb23 h) (spinTotal A V V a) := by
  show _ * _ = _ * _
  rw [lift_bond, spinTotal, add_assoc, ← kronecker_add, mul_add, add_mul]
  simp only [← mul_kronecker_mul, one_mul, mul_one, hi a]

theorem bond_crossing {h : Two d} (hi : Invariant V h) (a : Fin N) :
    Commute (emb23 h) (crossing A V a) := by
  show _ * _ = _ * _
  rw [lift_bond, crossing_eq]
  simp only [Finset.mul_sum, Finset.sum_mul, smul_mul_assoc, mul_smul_comm,
    ← mul_kronecker_mul, one_mul, mul_one]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
    congrArg (fun X => _ • (A.T c ⊗ₖ X)) (hi b)

variable {V} {h : Two d} {σ : ℝ}

/-- The normalization is fixed by the oriented commutator in the
one-direction test. -/
theorem bond_fixed {a : Fin N} (ht : Test V h σ (V.T a)) :
    adM (emb23 h) (fixed (ι := ι) V a) =
      (-Complex.I * (σ:ℂ)/2) • (leg₂ V a - leg₃ V a) := by
  rw [fixed_eq, lift_bond, ad_apply, ← mul_kronecker_mul, ← mul_kronecker_mul,
    one_mul, ← kron_sub, ← ad_apply, map_smul, oriented_apply, ht, smul_smul, leg₂, leg₃,
    kronecker_smul, kron_sub]
  congr 1
  ring

theorem bond_constant {a : Fin N} (hi : Invariant V h) (ht : Test V h σ (V.T a)) (u : ℝ) :
    let W := (-Complex.I * (σ:ℂ)/2) • (leg₂ (ι := ι) V a - leg₃ V a)
    adM (emb23 h) (before A V a + (u : ℂ) • leg₁ A a) = W ∧
      adM (emb23 h) (after A V a + (u : ℂ) • leg₁ A a) = W := by
  have hx := ad_eq_zero (bond_crossing A V hi a).eq
  have ha := ad_eq_zero (spectator₂₃ A h a).eq
  rw [emb23Hom_apply] at ha
  simp only [before, after, map_add, map_neg, map_smul, hx, ha, smul_zero, neg_zero, add_zero,
    zero_add, bond_fixed ht, and_self]

end Coincident

end Kpz.Yangian
