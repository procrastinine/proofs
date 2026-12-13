module

public import Mbl.Probability.Pencil
public import Mbl.Memory.Bounds

/-!
# Compression to an energy window

If no orthogonal pair in a window has a large transition or a large
difference of expectations, the observable is close to a scalar throughout
that spectral subspace. A residual estimate controls the error for vectors
which have a small component outside the window.
-/

@[expose] public section
noncomputable section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace Mbl.Probability.Packet

open Memory

variable {ι : Type*} [Fintype ι]

/-- Euclidean norm of a column vector. -/
def size (x : ι → ℂ) := ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖

lemma size_nonneg (x : ι → ℂ) : 0 ≤ size x := norm_nonneg _

lemma size_pos {x : ι → ℂ} (h : x ≠ 0) : 0 < size x := by
  apply norm_pos_iff.mpr
  intro he
  exact h (by simpa using congrArg (WithLp.ofLp (p := 2)) he)

lemma size_sq (x : ι → ℂ) : size x ^ 2 = ∑ i, ‖x i‖ ^ 2 :=
  EuclideanSpace.norm_sq_eq (WithLp.toLp 2 x : EuclideanSpace ℂ ι)

lemma dot_self (x : ι → ℂ) : star x ⬝ᵥ x = (size x : ℂ) ^ 2 := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (WithLp.toLp 2 x : EuclideanSpace ℂ ι)
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
  exact h

lemma size_unit {x : ι → ℂ} (hx : star x ⬝ᵥ x = 1) : size x = 1 := by
  rw [dot_self, ← Complex.ofReal_pow, ← Complex.ofReal_one, Complex.ofReal_inj] at hx
  nlinarith [size_nonneg x]

lemma dot_bound (x y : ι → ℂ) : ‖star x ⬝ᵥ y‖ ≤ size x * size y := by
  have h := norm_inner_le_norm (𝕜 := ℂ)
    (WithLp.toLp 2 x : EuclideanSpace ℂ ι) (WithLp.toLp 2 y)
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
  exact h

lemma size_mono {x y : ι → ℂ} (h : ∀ i, ‖x i‖ ≤ ‖y i‖) : size x ≤ size y := by
  apply le_of_sq_le_sq _ (size_nonneg _)
  rw [size_sq, size_sq]
  exact sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) _

lemma norm_sum_bound (x : ι → ℂ) :
    ∑ i, ‖x i‖ ≤ Real.sqrt (Fintype.card ι) * size x := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun _ : ι => 1) (fun i => ‖x i‖)
  simpa [← size_sq, Real.sqrt_sq (size_nonneg x)] using h

lemma elem_entry_bound (A : Matrix ι ι ℂ) {z : ℝ} (hz : 0 ≤ z) (x y : ι → ℂ)
    (ha : ∀ i j, x i ≠ 0 → y j ≠ 0 → ‖A i j‖ ≤ z) :
    ‖elem x A y‖ ≤ Fintype.card ι * z * size x * size y := by
  have h (i j : ι) : ‖star (x i) * (A i j * y j)‖ ≤ ‖x i‖ * z * ‖y j‖ := by
    by_cases hi : x i = 0
    · simp [hi]
    by_cases hj : y j = 0
    · simp [hj]
    rw [norm_mul, norm_star, norm_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ha i j hi hj)
      (norm_nonneg _)) (norm_nonneg _)
  simp only [elem, dotProduct, mulVec, Pi.star_apply, mul_sum]
  calc
    _ ≤ ∑ i, ∑ j, ‖x i‖ * z * ‖y j‖ := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
      exact (norm_sum_le _ _).trans (sum_le_sum fun j _ => h i j)
    _ = (∑ i, ‖x i‖) * z * ∑ j, ‖y j‖ := by simp only [← mul_sum, ← sum_mul]
    _ ≤ Real.sqrt (Fintype.card ι) * size x * z *
        (Real.sqrt (Fintype.card ι) * size y) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (norm_sum_bound x) hz) (norm_sum_bound y)
        (by positivity) (mul_nonneg (mul_nonneg (by positivity) (size_nonneg _)) hz)
    _ = _ := by
      have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
      linear_combination z * size x * size y * hs

variable [DecidableEq ι] {U H T : Matrix ι ι ℂ} {E : ι → ℝ} {w z σ : ℝ}

lemma size_mulVec (A : Matrix ι ι ℂ) (x : ι → ℂ) : size (A *ᵥ x) ≤ ‖A‖ * size x :=
  Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 x : EuclideanSpace ℂ ι)

lemma elem_bound (A : Matrix ι ι ℂ) (x y : ι → ℂ) :
    ‖elem x A y‖ ≤ ‖A‖ * size x * size y := by
  refine (dot_bound _ _).trans ((mul_le_mul_of_nonneg_left (size_mulVec A y)
    (size_nonneg x)).trans_eq ?_)
  ring

lemma col_dot (hU : U ∈ unitary (Matrix ι ι ℂ)) (i j : ι) :
    star (U.col i) ⬝ᵥ U.col j = if i = j then 1 else 0 := by
  have h := congrArg (fun A : Matrix ι ι ℂ => A i j) (Unitary.mem_iff.mp hU).1
  change (star U * U) i j = (1 : Matrix ι ι ℂ) i j at h
  rw [Matrix.one_apply] at h
  simpa [Matrix.mul_apply, star_eq_conjTranspose, dotProduct] using h

lemma col_unit (hU : U ∈ unitary (Matrix ι ι ℂ)) (i : ι) :
    star (U.col i) ⬝ᵥ U.col i = 1 := by simp [col_dot hU]

omit [DecidableEq ι] in
lemma col_elem (U T : Matrix ι ι ℂ) (i j : ι) :
    elem (U.col i) T (U.col j) = coords U T i j := by
  rw [coords, Matrix.mul_assoc]
  simp [elem, dotProduct, mulVec, Matrix.mul_apply, star_eq_conjTranspose]

lemma col_eigen (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E) (i : ι) :
    H *ᵥ U.col i = (E i : ℂ) • U.col i := by
  have h : H * U = U * realDiag E := by
    rw [← hE, coords, ← Matrix.mul_assoc U, ← Matrix.mul_assoc U,
      (Unitary.mem_iff.mp hU).2, one_mul]
  funext j
  change (H * U) j i = (E i : ℂ) * U j i
  rw [h, realDiag, mul_diagonal, mul_comm]

omit [DecidableEq ι] in
lemma elem_coords (U T : Matrix ι ι ℂ) (x y : ι → ℂ) :
    elem (U *ᵥ x) T (U *ᵥ y) = elem x (coords U T) y := by
  rw [elem, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, elem,
    coords, star_eq_conjTranspose, Matrix.mul_assoc]

lemma dot_unitary (hU : U ∈ unitary (Matrix ι ι ℂ)) (x y : ι → ℂ) :
    star (U *ᵥ x) ⬝ᵥ U *ᵥ y = star x ⬝ᵥ y := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← star_eq_conjTranspose,
    (Unitary.mem_iff.mp hU).1, one_mulVec]

lemma size_unitary (hU : U ∈ unitary (Matrix ι ι ℂ)) (x : ι → ℂ) :
    size (U *ᵥ x) = size x := by
  have h := dot_unitary hU x x
  rw [dot_self, dot_self, ← Complex.ofReal_pow, ← Complex.ofReal_pow,
    Complex.ofReal_inj] at h
  exact le_antisymm (le_of_sq_le_sq h.le (size_nonneg _))
    (le_of_sq_le_sq h.ge (size_nonneg _))



def colState (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E) (i : ι) :
    State H := ⟨E i, U.col i, col_unit hU i, col_eigen hU hE i⟩

lemma off_diagonal (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (hv : ¬ Visible H T w z) {i j : ι} (hne : i ≠ j) (hg : |E i - E j| ≤ w) :
    ‖coords U T i j‖ < z ∧ ‖coords U T i i - coords U T j j‖ < z := by
  have ho : star (U.col i) ⬝ᵥ U.col j = 0 := by simp [col_dot hU, hne]
  have h : ¬ (z ≤ ‖coords U T i i - coords U T j j‖ ∨ z ≤ ‖coords U T i j‖) := by
    simp only [← col_elem]
    exact fun h => hv ⟨colState hU hE i, colState hU hE j, hg, ho, h⟩
  exact ⟨lt_of_not_ge fun ht => h (Or.inr ht), lt_of_not_ge fun ht => h (Or.inl ht)⟩

/-- In the eigenbasis, subtract the expectation at a specified level. -/
def centered (U T : Matrix ι ι ℂ) (i : ι) :=
  coords U T - coords U T i i • (1 : Matrix ι ι ℂ)

lemma centered_bound (hU : U ∈ unitary (Matrix ι ι ℂ)) (T : Matrix ι ι ℂ) (i : ι) :
    ‖centered U T i‖ ≤ 2 * ‖T‖ := by
  let : Nonempty ι := ⟨i⟩
  have hi := entry_le_opNorm (coords U T) i i
  rw [coords_norm hU] at hi
  refine (norm_sub_le _ _).trans ?_
  rw [coords_norm hU, norm_smul, norm_one, mul_one, two_mul]
  exact add_le_add le_rfl hi

lemma centered_entry (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (hz : 0 ≤ z) (hv : ¬ Visible H T w z) {i j k : ι}
    (hj : |E j - E i| ≤ w / 2) (hk : |E k - E i| ≤ w / 2) :
    ‖centered U T i j k‖ ≤ z := by
  rw [centered, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases he : j = k
  · subst k
    rw [ite_eq_left rfl, mul_one]
    by_cases hj' : j = i
    · simpa [hj'] using hz
    · exact (off_diagonal hU hE hv hj' (by linarith [abs_nonneg (E j - E i)])).2.le
  · rw [ite_eq_right he, mul_zero, sub_zero]
    refine (off_diagonal hU hE hv he ?_).1.le
    refine (abs_sub_le _ (E i) _).trans ?_
    rw [abs_sub_comm (E i)]
    linarith

/-- The estimate holds for arbitrary vectors in the spectral subspace. -/
theorem compression (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (hz : 0 ≤ z) (hv : ¬ Visible H T w z) (i : ι) (x y : ι → ℂ)
    (hx : ∀ j, x j ≠ 0 → |E j - E i| ≤ w / 2)
    (hy : ∀ j, y j ≠ 0 → |E j - E i| ≤ w / 2) :
    ‖elem (U *ᵥ x) T (U *ᵥ y) - coords U T i i * (star x ⬝ᵥ y)‖ ≤
      Fintype.card ι * z * size x * size y := by
  have he := elem_entry_bound (centered U T i) hz x y (fun j k hj hk =>
    centered_entry hU hE hz hv (hx j hj) (hy k hk))
  rw [elem_coords]
  simpa only [elem, centered, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] using he

theorem unit_compression (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (hz : 0 ≤ z) (hv : ¬ Visible H T w z) (i : ι) (x : ι → ℂ)
    (hu : star x ⬝ᵥ x = 1) (hx : ∀ j, x j ≠ 0 → |E j - E i| ≤ w / 2) :
    |(elem (U *ᵥ x) T (U *ᵥ x)).re - (coords U T i i).re| ≤ Fintype.card ι * z := by
  rw [← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  simpa only [hu, size_unit hu, mul_one] using compression hU hE hz hv i x x hx hx

/-- Orthogonal projection in the energy basis. -/
def keep (E : ι → ℝ) (w : ℝ) (i : ι) (x : ι → ℂ) (j : ι) :=
  if |E j - E i| ≤ w / 2 then x j else 0

omit [DecidableEq ι] [Fintype ι] in
lemma keep_support (E : ι → ℝ) (w : ℝ) (i : ι) (x : ι → ℂ) (j : ι)
    (h : keep E w i x j ≠ 0) : |E j - E i| ≤ w / 2 := by
  by_contra hn
  exact h (ite_eq_right hn)

omit [DecidableEq ι] in
lemma size_keep (E : ι → ℝ) (w : ℝ) (i : ι) (x : ι → ℂ) :
    size (keep E w i x) ≤ size x := by
  apply size_mono
  intro j
  unfold keep
  split <;> simp

omit [DecidableEq ι] in
lemma size_smul (r : ℂ) (x : ι → ℂ) : size (r • x) = ‖r‖ * size x :=
  norm_smul r (WithLp.toLp 2 x : EuclideanSpace ℂ ι)

lemma residual_coords (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (i : ι) (y : ι → ℂ) (j : ι) :
    (star U *ᵥ (H *ᵥ y - (E i : ℂ) • y)) j =
      ((E j - E i : ℝ) : ℂ) * (star U *ᵥ y) j := by
  have he : star U * H = realDiag E * star U := by
    rw [← hE, coords, Matrix.mul_assoc (star U * H), (Unitary.mem_iff.mp hU).2, mul_one]
  rw [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec_mulVec,
    he, ← mulVec_mulVec, realDiag, mulVec_diagonal, Complex.ofReal_sub, sub_mul]

theorem leakage (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (hw : 0 < w) (i : ι) (y : ι → ℂ) :
    size (star U *ᵥ y - keep E w i (star U *ᵥ y)) ≤
      2 / w * size (H *ᵥ y - (E i : ℂ) • y) := by
  let r := H *ᵥ y - (E i : ℂ) • y
  have h : size ((((2 / w : ℝ) : ℂ)) • (star U *ᵥ r)) = 2 / w * size r := by
    rw [size_smul, size_unitary (Unitary.star_mem hU), Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < 2 / w)]
  rw [← h]
  apply size_mono
  intro j
  rw [Pi.sub_apply, keep, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2 / w), residual_coords hU hE, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, ← mul_assoc]
  split
  · rw [sub_self, norm_zero]
    positivity
  · next hj =>
    rw [sub_zero]
    refine le_mul_of_one_le_left (norm_nonneg _) ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hw]
    linarith



lemma centered_eval (hU : U ∈ unitary (Matrix ι ι ℂ)) (T : Matrix ι ι ℂ)
    (i : ι) (x y : ι → ℂ) :
    elem (star U *ᵥ x) (centered U T i) (star U *ᵥ y) =
      elem x T y - coords U T i i * (star x ⬝ᵥ y) := by
  have h : ∀ x, U *ᵥ star U *ᵥ x = x := fun x => by
    rw [mulVec_mulVec, (Unitary.mem_iff.mp hU).2, one_mulVec]
  have e := elem_coords U T (star U *ᵥ x) (star U *ᵥ y)
  rw [h, h] at e
  rw [e, centered, elem, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul, dot_unitary (Unitary.star_mem hU)]
  rfl

omit [DecidableEq ι] in
private lemma elem_split (A : Matrix ι ι ℂ) (x y p q : ι → ℂ) :
    ‖elem x A y‖ ≤ ‖elem p A q‖ + ‖elem (x - p) A y‖ + ‖elem p A (y - q)‖ := by
  have he : elem x A y = elem p A q + elem (x - p) A y + elem p A (y - q) := by
    simp only [elem, star_sub, sub_dotProduct, mulVec_sub, dotProduct_sub]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)

/-- The term due to the residuals is independent of the matrix size. -/
theorem bilinear (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (hw : 0 < w) (hz : 0 ≤ z) (hv : ¬ Visible H T w z) (i : ι) (x y : ι → ℂ) :
    ‖elem x T y - coords U T i i * (star x ⬝ᵥ y)‖ ≤
      Fintype.card ι * z * size x * size y + 4 * ‖T‖ / w *
        (size (H *ᵥ x - (E i : ℂ) • x) * size y +
          size x * size (H *ᵥ y - (E i : ℂ) • y)) := by
  let a := star U *ᵥ x
  let b := star U *ᵥ y
  let p := keep E w i a
  let q := keep E w i b
  let A := centered U T i
  have ha : size a = size x := size_unitary (Unitary.star_mem hU) x
  have hb : size b = size y := size_unitary (Unitary.star_mem hU) y
  have hp : size p ≤ size x := (size_keep _ _ _ a).trans_eq ha
  have hq : size q ≤ size y := (size_keep _ _ _ b).trans_eq hb
  have hxy : ‖elem p A q‖ ≤ Fintype.card ι * z * size x * size y := by
    have e := elem_entry_bound A hz p q (fun j k hj hk =>
      centered_entry hU hE hz hv (keep_support _ _ _ _ j hj) (keep_support _ _ _ _ k hk))
    exact e.trans (mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity)) hq
      (size_nonneg _) (mul_nonneg (by positivity) (size_nonneg _)))
  have hx : ‖elem (a - p) A b‖ ≤ 2 * ‖T‖ *
      (2 / w * size (H *ᵥ x - (E i : ℂ) • x)) * size y := by
    refine (elem_bound _ _ _).trans ?_
    rw [hb]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (centered_bound hU _ _)
      (leakage hU hE hw i x) (size_nonneg _) (by positivity)) (size_nonneg _)
  have hy : ‖elem p A (b - q)‖ ≤ 2 * ‖T‖ * size x *
      (2 / w * size (H *ᵥ y - (E i : ℂ) • y)) := by
    refine (elem_bound _ _ _).trans ?_
    exact mul_le_mul (mul_le_mul (centered_bound hU _ _) hp (size_nonneg _) (by positivity))
      (leakage hU hE hw i y) (size_nonneg _) (mul_nonneg (by positivity) (size_nonneg _))
  rw [← centered_eval hU]
  refine (elem_split A a b p q).trans ((add_le_add (add_le_add hxy hx) hy).trans_eq ?_)
  ring

theorem residual (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (hw : 0 < w) (hz : 0 ≤ z) (hv : ¬ Visible H T w z) (i : ι) (y : ι → ℂ)
    (hr : size (H *ᵥ y - (E i : ℂ) • y) ≤ σ * size y) :
    ‖elem y T y - coords U T i i * (star y ⬝ᵥ y)‖ ≤
      (Fintype.card ι * z + 8 * ‖T‖ * σ / w) * size y ^ 2 := by
  refine (bilinear hU hE hw hz hv i y y).trans ?_
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right hr (size_nonneg _))
      (mul_le_mul_of_nonneg_left hr (size_nonneg _))) (by positivity))).trans_eq ?_
  ring

/-- A nonzero approximate eigenvector has the same normalized expectation
as the reference column up to the compression and leakage errors. -/
theorem ratio (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (hw : 0 < w) (hz : 0 ≤ z) (hv : ¬ Visible H T w z) (i : ι) (y : ι → ℂ)
    (hy : y ≠ 0) (hr : size (H *ᵥ y - (E i : ℂ) • y) ≤ σ * size y) :
    |(elem y T y).re / size y ^ 2 - (coords U T i i).re| ≤
      Fintype.card ι * z + 8 * ‖T‖ * σ / w := by
  have h := (Complex.abs_re_le_norm _).trans (residual hU hE hw hz hv i y hr)
  rw [Complex.sub_re, dot_self, ← Complex.ofReal_pow, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at h
  have hp := pow_pos (size_pos hy) 2
  rw [div_sub' hp.ne', abs_div, abs_of_pos hp, div_le_iff₀ hp,
    mul_comm (size y ^ 2) ]
  exact h

end Mbl.Probability.Packet
