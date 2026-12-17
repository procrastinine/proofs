import Kpz.Yangian.HighestFunctional
import Kpz.Rows.Reality

/-!
# A real form in every highest-weight representation

Conjugating the coefficients of every lowering word defines an
antiunitary. To check independence of the chosen expression, keep
the two expressions in a pair until equality of Gram matrices has
been proved. This avoids choosing a basis of independent words.
-/

noncomputable section

open Matrix Finset Kpz.LaxFamily Kpz.Rows
open scoped ComplexOrder

namespace Kpz.Yangian.RootBasis

variable {N d : ℕ} {G : LieAlg N} {V : Rep G (Fin d)}
    {I J : Type*} [Fintype I] [Fintype J] {R : RootBasis V I J}
    {x : Matrix (Fin d) Unit ℂ} {ν : I → ℝ}

/-- Two expressions in the same lowering words with conjugate
coefficients. The column itself need not be real. -/
inductive ConjugateWords (R : RootBasis V I J) (x : Matrix (Fin d) Unit ℂ) :
    One d → One d → Prop
  | start (c : Matrix Unit (Fin d) ℂ) : ConjugateWords R x (x * c) (x * cj c)
  | zero : ConjugateWords R x 0 0
  | add {A B C D} : ConjugateWords R x A B → ConjugateWords R x C D →
      ConjugateWords R x (A+C) (B+D)
  | smul (z : ℂ) {A B} : ConjugateWords R x A B →
      ConjugateWords R x (z • A) (star z • B)
  | lower (j : J) {A B} : ConjugateWords R x A B →
      ConjugateWords R x (R.F j * A) (R.F j * B)

namespace ConjugateWords

variable {A B C D : One d}

lemma exists_pair (h : R.Lowered x A) : ∃ B, R.ConjugateWords x A B := by
  induction h with
  | start c => exact ⟨_,.start c⟩
  | zero => exact ⟨_,.zero⟩
  | add _ _ h k =>
    obtain ⟨_,ha⟩ := h
    obtain ⟨_,hb⟩ := k
    exact ⟨_,.add ha hb⟩
  | smul z _ ih =>
    obtain ⟨_,h⟩ := ih
    exact ⟨_,.smul z h⟩
  | lower j _ ih =>
    obtain ⟨_,h⟩ := ih
    exact ⟨_,.lower j h⟩

lemma real_mul (h : R.ConjugateWords x A B) (z : ℝ) :
    R.ConjugateWords x ((z : ℂ) • A) ((z : ℂ) • B) := by
  simpa only [Complex.star_def, Complex.conj_ofReal] using h.smul z

lemma neg (h : R.ConjugateWords x A B) : R.ConjugateWords x (-A) (-B) := by
  simpa only [star_neg, star_one, neg_one_smul] using h.smul (-1)

lemma sum {L : Type*} [Fintype L] {f g : L → One d}
    (h : ∀ i, R.ConjugateWords x (f i) (g i)) :
    R.ConjugateWords x (∑ i, f i) (∑ i, g i) := by
  classical
  induction (Finset.univ : Finset L) using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact .add (h i) ih

lemma cartan (h : R.ConjugateWords x A B) (hx : R.HighestColumn ν x) (a : I) :
    R.ConjugateWords x (R.H a * A) (R.H a * B) := by
  induction h with
  | start c =>
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hx.cartan, Matrix.smul_mul, Matrix.smul_mul]
    exact real_mul (.start _) _
  | zero => rw [mul_zero]; exact .zero
  | add _ _ hi hj => rw [mul_add, mul_add]; exact .add hi hj
  | smul z _ hi => rw [mul_smul_comm, mul_smul_comm]; exact hi.smul z
  | lower j h ih =>
    have he := R.eig_lower a j
    rw [ad_apply, sub_eq_iff_eq_add] at he
    simp only [← mul_assoc (R.H a), he, add_mul, smul_mul_assoc, mul_assoc (R.F j), neg_smul,
      neg_mul]
    exact .add (real_mul (.lower j h) _).neg (.lower j ih)

lemma diagonal (h : R.ConjugateWords x A B) (hx : R.HighestColumn ν x)
    (hV : V.cT ≠ 0) (j : J) :
    R.ConjugateWords x (adM (R.E j) (R.F j) * A) (adM (R.E j) (R.F j) * B) := by
  obtain ⟨z,hz⟩ := R.coroot hV j
  have hh : (adM (R.E j) (R.F j))ᴴ = adM (R.E j) (R.F j) := by
    simp only [ad_apply, RootBrackets.F, conjTranspose_sub, conjTranspose_mul,
      conjTranspose_conjTranspose]
  have hk := congrArg conjTranspose hz
  rw [hh, conjTranspose_sum] at hk
  simp only [conjTranspose_smul,R.herm] at hk
  have hc := sum (fun a => (h.cartan hx a).smul (z a))
  simp only [← smul_mul_assoc, ← Finset.sum_mul, ← hz, ← hk] at hc
  exact hc

lemma raising (h : R.ConjugateWords x A B) (hx : R.HighestColumn ν x)
    (hV : V.cT ≠ 0) (i : J) :
    R.ConjugateWords x (R.E i * A) (R.E i * B) := by
  induction h generalizing i with
  | start c =>
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hx.raised, Matrix.zero_mul, Matrix.zero_mul]
    exact .zero
  | zero => rw [mul_zero]; exact .zero
  | add _ _ hi hj => rw [mul_add, mul_add]; exact .add (hi i) (hj i)
  | smul z _ hi => rw [mul_smul_comm, mul_smul_comm]; exact (hi i).smul z
  | @lower j M N h ih =>
    have he : R.E i * R.F j = adM (R.E i) (R.F j) + R.F j * R.E i := by
      rw [ad_apply, sub_add_cancel]
    simp only [← mul_assoc (R.E i), he, add_mul, mul_assoc (R.F j)]
    refine .add ?_ (.lower j (ih i))
    by_cases hij : i = j
    · subst i
      exact h.diagonal hx hV j
    rw [ad_skew, RootBrackets.F, R.mixed j i (Ne.symm hij), neg_mul, neg_mul,
      Finset.sum_mul, Finset.sum_mul]
    apply neg
    apply sum
    intro k
    simp only [add_mul, smul_mul_assoc]
    exact .add ((ih k).real_mul _) ((h.lower k).real_mul _)

/-- Conjugation preserves the squared length of the highest column. -/
lemma real_length (x : Matrix (Fin d) Unit ℂ) : cj (xᴴ * x) = xᴴ * x := by
  have h : (xᴴ * x)ᴴ = xᴴ * x := by rw [conjTranspose_mul,conjTranspose_conjTranspose]
  ext i j
  cases i; cases j
  exact congrArg (fun y => y () ()) h

lemma row (h : R.ConjugateWords x A B) (hx : R.HighestColumn ν x) :
    xᴴ * B = cj (xᴴ * A) := by
  induction h with
  | start c =>
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, cj_mul, real_length]
  | zero => simp [cj]
  | add _ _ hi hj => rw [Matrix.mul_add, Matrix.mul_add, cj_add, hi, hj]
  | smul z _ hi => rw [Matrix.mul_smul, Matrix.mul_smul, cj_smul, hi]
  | lower j h ih =>
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hx.lower_left, Matrix.zero_mul, Matrix.zero_mul]
    simp [cj]

theorem gram (h : R.ConjugateWords x A B) (hx : R.HighestColumn ν x)
    (hV : V.cT ≠ 0) (g : R.ConjugateWords x C D) : Bᴴ * D = cj (Aᴴ * C) := by
  induction h generalizing C D with
  | start c =>
    rw [conjTranspose_mul, conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, cj_mul,
      cj_conjTranspose, g.row hx]
  | zero => simp [cj]
  | add _ _ hi hj =>
    rw [conjTranspose_add, conjTranspose_add, add_mul, add_mul, cj_add, hi g, hj g]
  | smul z _ hi =>
    rw [conjTranspose_smul, conjTranspose_smul, smul_mul_assoc, smul_mul_assoc, cj_smul, hi g]
  | lower j _ ih =>
    rw [conjTranspose_mul, conjTranspose_mul, RootBrackets.F, conjTranspose_conjTranspose,
      mul_assoc, mul_assoc]
    exact ih (g.raising hx hV j)

end ConjugateWords

theorem HighestColumn.real_form (hx : R.HighestColumn ν x) (hV : V.cT ≠ 0) :
    ∃ W : One d, W * Wᴴ = 1 ∧
      (∀ a, W * cj (R.H a) * Wᴴ = R.H a) ∧ (∀ j, W * cj (R.E j) * Wᴴ = R.E j) := by
  obtain ⟨W,hw⟩ := ConjugateWords.exists_pair (Lowered.all hx hV 1)
  have hc := hw.gram hx hV hw
  rw [conjTranspose_one, one_mul, cj_one] at hc
  have hu := mul_eq_one_comm.mp hc
  have he (M : One d) (h : R.ConjugateWords x (M * 1) (M * W)) :
      W * cj M * Wᴴ = M := by
    have hp := hw.gram hx hV h
    rw [conjTranspose_one, one_mul, mul_one] at hp
    rw [← hp, ← mul_assoc W, hu, one_mul, mul_assoc, hu, mul_one]
  exact ⟨W,hu,fun a => he _ (hw.cartan hx a), fun j => he _ (hw.raising hx hV j)⟩

end Kpz.Yangian.RootBasis
