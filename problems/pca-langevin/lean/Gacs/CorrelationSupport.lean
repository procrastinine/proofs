import Gacs.CorrelationInformation

/-!
# Removing zero eigenvalues without changing the entropy

A zero on a marginal diagonal kills an entire slice of a purification.
Removal of all such slices only takes submatrices in the operator
Schmidt rank computation.
-/

noncomputable section
namespace Gacs.Correlation
open Matrix Finset
open Gacs.Erasure (entropy)
open scoped ComplexConjugate

variable {I J E : Type*} [Fintype I] [Fintype J] [Fintype E]
  [DecidableEq I] [DecidableEq J] [DecidableEq E]

abbrev SupportIndex (p : I → ℝ) := {i : I // p i ≠ 0}

def restrict (p : I → ℝ) (i : SupportIndex p) := p i.val

omit [DecidableEq I] in
theorem support_sum {R : Type*} [AddCommMonoid R] (p : I → ℝ) (f : I → R)
    (h : ∀ i, p i = 0 → f i = 0) :
    ∑ i : SupportIndex p, f i.val = ∑ i, f i := by
  have he := Fintype.sum_subtype_add_sum_subtype (fun i => p i ≠ 0) f
  rw [← he]
  have hz : ∑ i : {i : I // ¬ p i ≠ 0}, f i.val = 0 :=
    sum_eq_zero fun i _ => h _ (not_not.mp i.property)
  rw [hz,add_zero]

omit [DecidableEq I] in
theorem support_entropy (p : I → ℝ) : entropy (restrict p) = entropy p :=
  support_sum p (fun i => p i * -Real.log (p i)) (fun i e => by simp [e])

omit [DecidableEq I] [DecidableEq J] in
theorem support_pair {R : Type*} [AddCommMonoid R] (a : I → ℝ) (b : J → ℝ)
    (f : I × J → R) (hl : ∀ i j, a i = 0 → f (i,j) = 0)
    (hr : ∀ i j, b j = 0 → f (i,j) = 0) :
    ∑ z : SupportIndex a × SupportIndex b, f (z.1.val,z.2.val) = ∑ z, f z := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  have he (i : I) : ∑ j : SupportIndex b, f (i,j.val) = ∑ j, f (i,j) :=
    support_sum b (fun j => f (i,j)) (hr i)
  simp_rw [he]
  exact support_sum a (fun i => ∑ j, f (i,j)) fun i hi => sum_eq_zero fun j _ => hl i j hi

omit [Fintype I] [DecidableEq J] in
theorem HasWeights.zero {f : I → J → ℂ} {a : I → ℝ} (h : HasWeights f a)
    {i : I} (hi : a i = 0) (j : J) : f i j = 0 := by
  have hz := (sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg ‖f i k‖)).mp
    ((h.diag i).trans hi) j (mem_univ j)
  simpa using hz

omit [Fintype I] [DecidableEq J] in
theorem HasWeights.positive {f : I → J → ℂ} {a : I → ℝ} (h : HasWeights f a)
    (i : SupportIndex a) : 0 < restrict a i := by
  refine lt_of_le_of_ne ?_ (Ne.symm i.property)
  rw [restrict,← h.diag]
  exact sum_nonneg fun _ _ => sq_nonneg _

structure FullSpectra (A : Matrix (I × J) E ℂ) (p : E → ℝ) (a : I → ℝ) (b : J → ℝ) : Prop where
  left : HasWeights (rows A) a
  right : HasWeights (cols A) b
  joint : HasWeights (component A) p
  normalized : ∑ e, p e = 1

def reduced (A : Matrix (I × J) E ℂ) (p : E → ℝ) (a : I → ℝ) (b : J → ℝ) :
    Matrix (SupportIndex a × SupportIndex b) (SupportIndex p) ℂ :=
  Matrix.of fun z e => A (z.1.val,z.2.val) e.val

variable {A : Matrix (I × J) E ℂ} {p : E → ℝ} {a : I → ℝ} {b : J → ℝ}

theorem FullSpectra.trim (h : FullSpectra A p a b) :
    Spectra (reduced A p a b) (restrict p) (restrict a) (restrict b) := by
  have zl (i : I) (j : J) (e : E) (hi : a i = 0) : A (i,j) e = 0 :=
    h.left.zero hi (j,e)
  have zr (i : I) (j : J) (e : E) (hj : b j = 0) : A (i,j) e = 0 := by
    simpa [cols] using h.right.zero hj (i,e)
  have ze (i : I) (j : J) (e : E) (he : p e = 0) : A (i,j) e = 0 :=
    h.joint.zero he (i,j)
  refine ⟨?_,?_,?_,(support_sum p p (fun _ e => e)).trans h.normalized,
    h.joint.positive,h.left.positive,h.right.positive⟩
  · intro i k
    have hh := h.left i.val k.val
    simp only [Subtype.val_inj] at hh
    refine Eq.trans ?_ hh
    exact support_pair b p (fun z => rows A i.val z * conj (rows A k.val z))
      (fun j e hj => by simp [rows,zr _ _ _ hj])
      (fun j e he => by simp [rows,ze _ _ _ he])
  · intro i k
    have hh := h.right i.val k.val
    simp only [Subtype.val_inj] at hh
    refine Eq.trans ?_ hh
    exact support_pair a p (fun z => cols A i.val z * conj (cols A k.val z))
      (fun j e hj => by simp [cols,zl _ _ _ hj])
      (fun j e he => by simp [cols,ze _ _ _ he])
  · intro i k
    have hh := h.joint i.val k.val
    simp only [Subtype.val_inj] at hh
    refine Eq.trans ?_ hh
    exact support_pair a b (fun z => A z i.val * conj (A z k.val))
      (fun j e hj => by simp [zl _ _ _ hj])
      (fun j e he => by simp [zr _ _ _ he])

theorem FullSpectra.rank (h : FullSpectra A p a b) :
    (regroup (reduced A p a b * (reduced A p a b)ᴴ)).rank ≤ (regroup (A*Aᴴ)).rank := by
  let l := fun z : SupportIndex a × SupportIndex a => (z.1.val,z.2.val)
  let r := fun z : SupportIndex b × SupportIndex b => (z.1.val,z.2.val)
  have he : regroup (reduced A p a b * (reduced A p a b)ᴴ) =
      (regroup (A*Aᴴ)).submatrix l r := by
    ext x y
    simp only [regroup,Matrix.of_apply,submatrix_apply,l,r,Matrix.mul_apply,
      conjTranspose_apply,reduced]
    refine support_sum p (fun e => A (x.1.val,y.1.val) e * star (A (x.2.val,y.2.val) e)) ?_
    intro e he
    have hz : A (x.1.val,y.1.val) e = 0 := h.joint.zero he _
    simp [hz]
  rw [he]
  exact rank_submatrix_le _ _ _

theorem FullSpectra.information (h : FullSpectra A p a b) :
    entropy a + entropy b - entropy p ≤ Real.log (regroup (A*Aᴴ)).rank := by
  have hh := information_rank h.trim
  rw [support_entropy,support_entropy,support_entropy] at hh
  have he := h.trim
  have hm (e : SupportIndex p) : ∑ z, weight (reduced A p a b) e z = restrict p e :=
    he.joint.diag e
  have hn : Nonempty (SupportIndex p) := by
    by_contra! hz
    have he' := he.normalized
    simp at he'
  have pos : 0 < ((regroup (reduced A p a b * (reduced A p a b)ᴴ)).rank : ℝ) :=
    lt_of_lt_of_le (sum_pos (fun e _ => pow_pos
      (overlap_pos (fun _ _ => sq_nonneg _) he.scale_pos he.pp hm e) 2) univ_nonempty)
      (diagonal_le_rank _ he.left he.right he.pa he.pb)
  exact hh.trans (Real.log_le_log pos (Nat.cast_le.mpr h.rank))

end Gacs.Correlation
