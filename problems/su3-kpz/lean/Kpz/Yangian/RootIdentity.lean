import Kpz.Yangian.RootBrackets

/-!
# A coproduct identity for weighted root operators

Let K be the weighted sum of FᵢEᵢ on a site and ΔK the same sum
with both actions replaced by simultaneous actions. The difference
between the bracket of two ΔK and that of the two one-site totals
is minus the bracket of the oriented root pairs.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily
open scoped Kronecker

namespace Kpz.Yangian

variable {ι J : Type*} [Fintype J] [Fintype ι] [DecidableEq ι]

lemma ad_sum_left (F : J → Matrix ι ι ℂ) (A : Matrix ι ι ℂ) :
    adM (∑ j, F j) A = ∑ j, adM (F j) A := by
  rw [ad_skew, map_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => (ad_skew _ _).symm

lemma ad_smul_left (z : ℂ) (A B : Matrix ι ι ℂ) :
    adM (z • A) B = z • adM A B := by
  rw [ad_apply, smul_mul_assoc, mul_smul_comm, ← smul_sub, ad_apply]

namespace RootBrackets

variable {d : ℕ} (R : RootBrackets d J)

def weighted {M : Type*} [AddCommMonoid M] [Module ℂ M] (u : J → ℝ) (F : J → M) : M :=
  ∑ i, (u i : ℂ) • F i

lemma weighted_ad (u v : J → ℝ) (A B : J → Matrix ι ι ℂ) :
    adM (weighted u A) (weighted v B) - adM (weighted v A) (weighted u B) =
    ∑ i, ∑ j, det u v i j • adM (A i) (B j) := by
  simp only [weighted, ad_sum_left, ad_smul_left]
  simp only [map_sum, map_smul, Finset.smul_sum, smul_smul, det, sub_smul,
    Finset.sum_sub_distrib]

def K (u : J → ℝ) := weighted u R.block

def raised (u : J → ℝ) := weighted u R.step

def deltaK (u : J → ℝ) := weighted u (fun i => total (R.F i) * total (R.E i))

def skew (u : J → ℝ) := R.raised u - flip (R.raised u)

lemma deltaK_eq (u : J → ℝ) :
    R.deltaK u = total (R.K u) + R.raised u + flip (R.raised u) := by
  simp only [deltaK, K, raised, weighted, block, step, map_sum, map_smul, flip_kron,
    ← Finset.sum_add_distrib, ← smul_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [total_apply, mul_add, add_mul, ← mul_kronecker_mul, one_mul, mul_one]
  abel

lemma kronecker_neg (A B : One d) : A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  rw [← neg_one_smul ℂ B, kronecker_smul, neg_one_smul]

lemma mixed_step (i j : J) :
    adM (total (R.block i)) (R.step j) =
      adM (R.block i) (R.E j) ⊗ₖ R.F j -
        flip (adM (R.block i) (R.E j) ⊗ₖ R.F j)ᴴ := by
  have he : (R.block i)ᴴ = R.block i := by
    rw [block,F,conjTranspose_mul,conjTranspose_conjTranspose]
  rw [step, total_apply, ad_kron, conjTranspose_kronecker, flip_kron]
  have hf : (adM (R.block i) (R.E j))ᴴ = -adM (R.block i) (R.F j) := by
    rw [ad_apply, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
      he, ad_apply, F, neg_sub]
  rw [hf, F, conjTranspose_conjTranspose, kronecker_neg, sub_neg_eq_add]

lemma pair_step (i j : J) :
    adM (R.step i) (R.step j) =
      ∑ k, (R.N i j k : ℂ) • (R.E k ⊗ₖ (R.F i * R.F j) - (R.E j * R.E i) ⊗ₖ R.F k) := by
  rw [step, step, ad_pair_kron, R.raise, R.lower]
  simp only [sum_kron, kronecker_neg, kron_sum, smul_kronecker, kronecker_smul,
    smul_sub, Finset.sum_sub_distrib]
  rw [sub_eq_add_neg]

lemma remainder_flip (u v : J → ℝ) :
    flip (R.remainder u v)ᴴ =
    ∑ i, ∑ j, ∑ k, R.coeff u v i j k • (R.E k ⊗ₖ (R.F i * R.F j)) := by
  simp only [remainder, conjTranspose_sum, conjTranspose_smul, R.coeff_star,
    conjTranspose_kronecker, conjTranspose_mul, F, conjTranspose_conjTranspose, map_sum,
    map_smul, flip_kron]

lemma pair_identity (u v : J → ℝ) :
    adM (R.raised u) (R.raised v) - adM (R.raised v) (R.raised u) =
      flip (R.remainder u v)ᴴ - R.remainder u v := by
  rw [raised, raised, weighted_ad, R.remainder_flip]
  simp only [R.pair_step, Finset.smul_sum, smul_smul, smul_sub, Finset.sum_sub_distrib,
    remainder, coeff]

variable {R} {u v : J → ℝ} (hu : R.Weight u) (hv : R.Weight v)

include hu hv

lemma mixed_identity :
    adM (total (R.K u)) (R.raised v) - adM (total (R.K v)) (R.raised u) =
      R.remainder u v - flip (R.remainder u v)ᴴ := by
  have he (w : J → ℝ) : total (R.K w) = weighted w (fun i => total (R.block i)) := by
    simp only [K, weighted, map_sum, map_smul]
  rw [he, he, raised, raised, weighted_ad, ← collapse hu hv]
  simp only [R.mixed_step, smul_sub, Finset.sum_sub_distrib, conjTranspose_sum,
    conjTranspose_smul, det_star, map_sum, map_smul]

lemma zero_bracket :
    adM (total (R.K u)) (R.raised v) - adM (total (R.K v)) (R.raised u) +
    (adM (R.raised u) (R.raised v) - adM (R.raised v) (R.raised u)) = 0 := by
  rw [mixed_identity hu hv, R.pair_identity]
  abel

omit hu hv in
private lemma bracket_algebra (Q T A B C D : Two d)
    (h : adM Q B - adM T A + (adM A B - adM B A) = 0)
    (k : adM Q D - adM T C + (adM C D - adM D C) = 0) :
    adM (Q+A+C) (T+B+D) + adM (A-C) (B-D) = adM Q T := by
  simp only [ad_apply, mul_add, add_mul, mul_sub, sub_mul] at h k ⊢
  linear_combination (norm := abel) h + k

/-- The coproduct identity of the commuting-root obstruction. -/
theorem coproduct :
    adM (R.deltaK u) (R.deltaK v) + adM (R.skew u) (R.skew v) =
      total (adM (R.K u) (R.K v)) := by
  have he (X : One d) : flip (total X) = total X := by
    rw [total_apply, map_add, flip_kron, flip_kron, add_comm]
  have hf := congrArg (flip (d := d)) (zero_bracket hu hv)
  simp only [map_add, map_sub, flip_ad, he, map_zero] at hf
  rw [R.deltaK_eq, R.deltaK_eq, skew, skew, ← ad_total]
  exact bracket_algebra _ _ _ _ _ _ (zero_bracket hu hv) hf

end RootBrackets

end Kpz.Yangian
