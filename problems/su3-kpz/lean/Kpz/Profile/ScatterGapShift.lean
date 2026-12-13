import Kpz.Profile.ScatterGapSkew
import Kpz.Profile.ScatterCovariant

/-!
# Translating a quadratic monodromy

A common spectral shift on the two factors does not change their
quadratic exchange relations. After normalizing the constant
coefficient by a scalar, the last relation has a single factor of
this normalization.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Finset Kpz.LaxFamily

namespace Kpz.Profile.Scatter

open Gap

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {d : ℕ} [NeZero d]
  {S C W X : Tensor ι d}

lemma Brackets.left_scalar (h : Brackets S X) (z : ℂ) : Brackets (S + z • 1) X := by
  intro i j k l
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.add_mul, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul]
  split <;> simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero,
    add_sub_add_right_eq_sub] <;> exact h i j k l

lemma Brackets.sum (h : Brackets S X) (f : Brackets S W) : Brackets S (X + W) := by
  intro i j k l
  rw [Matrix.add_apply, Matrix.mul_add, Matrix.add_mul, add_sub_add_comm, h, f]
  simp only [Matrix.add_apply]
  split_ifs <;> abel

namespace RTT

def translated (S C : Tensor ι d) (z : ℂ) := C + z • S + z^2 • 1

lemma shifted_commutator (S C : Tensor ι d) (z : ℂ) (i j k l : Fin d) :
    adM (translated S C z i j) (translated S C z k l) =
      adM (C i j) (C k l) + z • adM (C i j) (S k l) +
      z • adM (S i j) (C k l) + z^2 • adM (S i j) (S k l) := by
  simp only [translated, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, adM_apply'',
    Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
  split_ifs <;> simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero] <;>
    module

set_option maxHeartbeats 600000 in
lemma translate (h : RTT S C) (z : ℂ) : RTT (S + (2*z) • 1) (translated S C z) := by
  constructor
  · exact (h.linear.sum (Brackets.one.smul _)).left_scalar _
  · exact ((h.mixed.sum (h.linear.smul _)).sum (Brackets.one.smul _)).left_scalar _
  intro i j k l
  rw [← adM_apply'', shifted_commutator]
  simp only [adM_apply'']
  rw [h.constant, h.mixed.flip, h.mixed, h.linear]
  simp only [translated, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul]
  split_ifs <;> simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero] <;>
    module

lemma normalized (h : RTT S C) {ρ : ℝ} (hp : 0 < ρ) (he : W = -((ρ:ℂ)⁻¹) • C) :
    Brackets S W ∧ ∀ i j k l, (ρ:ℂ) • adM (W i j) (W k l) =
      S k j * W i l - W k j * S i l := by
  subst W
  refine ⟨h.mixed.smul _,fun i j k l => ?_⟩
  simp only [Matrix.smul_apply, adM_apply'', Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
  have hn : (ρ:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [h.constant, smul_smul, smul_smul]
  have hρ : (ρ:ℂ) * (- (ρ:ℂ)⁻¹ * - (ρ:ℂ)⁻¹) = (ρ:ℂ)⁻¹ := by field_simp
  rw [mul_assoc (ρ:ℂ), hρ, neg_smul, ← smul_neg, neg_sub]

end RTT

end Kpz.Profile.Scatter
