module

public import Mbl.TraceBasis.Integration
public import Mbl.Measurement.Compression

/-!
# Enlarging the blocks of a measurement

A larger finite basis consists of equally many coordinates in each
of several smaller blocks. The old solution acts block diagonally.
The normalized square distance and optimal prediction errors of
two old bases are preserved when averaged across the blocks. Outcome
labels may be permuted independently when comparing compressions.
-/

@[expose] public section

noncomputable section

namespace Mbl.TraceBasis

open Finset Matrix Mbl.Memory MeasureTheory
open scoped ComplexOrder MatrixOrder

variable {K L B I J : Type*} [Fintype K] [Fintype L] [Fintype B]

/-- A bijection of coordinates identifies each smaller block. -/
def slice (e : L ≃ K × B) (M : Matrix L L ℂ) (b : B) : Matrix K K ℂ :=
  (M.submatrix e.symm e.symm).blockDiag b

/-- A family of small measurements is obtained by compression if
its outcomes agree with the diagonal blocks up to relabeling. -/
def Compresses (e : L ≃ K × B) (A : I → Matrix L L ℂ)
    (D : B → J → Matrix K K ℂ) : Prop :=
  ∀ b, ∃ σ : I ≃ J, ∀ i, slice e (A i) b = D b (σ i)

variable [DecidableEq B]

/-- Reuse one basis per small block in the larger space. -/
def enlarge (e : L ≃ K × B) (W : B → Matrix K K ℂ) : Matrix L L ℂ :=
  (blockDiagonal W).submatrix e e

lemma enlarge_unitary [DecidableEq K] [DecidableEq L] (e : L ≃ K × B)
    {W : B → Matrix K K ℂ} (hw : ∀ b, W b ∈ unitary (Matrix K K ℂ)) :
    enlarge e W ∈ unitary (Matrix L L ℂ) := by
  have h := Unitary.mem_iff.mp (Mbl.Measurement.block_unitary hw)
  simp only [star_eq_conjTranspose] at h
  simp only [enlarge, Unitary.mem_iff, star_eq_conjTranspose, conjTranspose_submatrix,
    submatrix_mul_equiv, h.1, h.2, submatrix_one_equiv, and_self]

omit [Fintype K] [Fintype L] [Fintype B] in
lemma measurable_enlarge {Ω : Type*} [MeasurableSpace Ω]
    (e : L ≃ K × B) {W : Ω → B → Matrix K K ℂ} (hw : ∀ b, Measurable fun x => W x b) :
    Measurable (fun x => enlarge e (W x)) := by
  refine Measurable.of_eval_matrix _ fun i j => ?_
  simp only [enlarge, submatrix_apply, blockDiagonal_apply]
  by_cases h : (e i).2 = (e j).2
  · simp only [h, ite_true]
    exact (hw _).eval_matrix
  · simp only [h, ite_false]
    exact measurable_const

lemma slice_coords (e : L ≃ K × B) (W : B → Matrix K K ℂ)
    (M : Matrix L L ℂ) (b : B) :
    slice e (coords (enlarge e W) M) b = coords (W b) (slice e M b) := by
  have hu : (enlarge e W).submatrix e.symm e.symm = blockDiagonal W := by
    ext i k
    simp [enlarge]
  rw [slice, coords, submatrix_mul _ _ _ _ _ e.symm.bijective,
    submatrix_mul _ _ _ _ _ e.symm.bijective, star_eq_conjTranspose,
    ← conjTranspose_submatrix, hu]
  ext i j
  exact Mbl.Measurement.coords_block W _ b i j

lemma coords_enlarge (e : L ≃ K × B) (W : B → Matrix K K ℂ)
    (M : Matrix L L ℂ) (b : B) (j : K) :
    coords (enlarge e W) M (e.symm (j,b)) (e.symm (j,b)) =
      coords (W b) (slice e M b) j j := by
  exact congrArg (fun N => N j j) (slice_coords e W M b)

/-- On old bases, the larger measurement has exactly the average
of the optimal errors of the smaller measurements. -/
theorem Compresses.basis_error {e : L ≃ K × B} {A : I → Matrix L L ℂ}
    {D : B → J → Matrix K K ℂ} (h : Compresses e A D) (W : B → Matrix K K ℂ) :
    basisError A (enlarge e W) = (∑ b, basisError (D b) (W b)) / (Fintype.card B : ℝ) := by
  have hc (b : B) (j : K) : columnError A (enlarge e W) (e.symm (j,b)) =
      columnError (D b) (W b) j := by
    obtain ⟨σ, hσ⟩ := h b
    unfold columnError
    simp_rw [coords_enlarge, hσ]
    rw [Equiv.iSup_comp σ (g := fun i => (coords (W b) (D b i) j j).re)]
  unfold basisError
  rw [← e.symm.sum_comp (columnError A (enlarge e W)), Fintype.sum_prod_type_right,
    Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul, div_mul_eq_div_div, Finset.sum_div]
  simp_rw [hc]

omit [DecidableEq B] in
lemma hsSq_reindex (e : L ≃ K) (M : Matrix K K ℂ) : hsSq (M.submatrix e e) = hsSq M := by
  rw [hsSq_eq_sum, hsSq_eq_sum, Fintype.card_congr e]
  congr 1
  exact (sum_congr rfl fun i _ => e.sum_comp
    (fun j => Complex.normSq (M (e i) j))).trans
    (e.sum_comp fun i => ∑ j, Complex.normSq (M i j))

lemma hsSq_enlarge (e : L ≃ K × B) (W : B → Matrix K K ℂ) :
    hsSq (enlarge e W) = (∑ b, hsSq (W b)) / (Fintype.card B : ℝ) := by
  rw [enlarge, hsSq_reindex]
  simp only [hsSq_eq_sum, Fintype.sum_prod_type_right, blockDiagonal_apply, Fintype.card_prod,
    Nat.cast_mul, div_mul_eq_div_div]
  rw [← Finset.sum_div]
  simp [apply_ite Complex.normSq]

lemma hsSq_enlarge_sub (e : L ≃ K × B) (W V : B → Matrix K K ℂ) :
    hsSq (enlarge e W - enlarge e V) =
      (∑ b, hsSq (W b - V b)) / (Fintype.card B : ℝ) := by
  have he : enlarge e W - enlarge e V = enlarge e (W - V) := by
    rw [enlarge, enlarge, enlarge, blockDiagonal_sub]
    rfl
  rw [he, hsSq_enlarge]
  rfl

omit [DecidableEq B] in
/-- Discarding off-block entries can only decrease the squared norm. -/
lemma hsSq_slice (e : L ≃ K × B) (M : Matrix L L ℂ) :
    (∑ b, hsSq (slice e M b)) / (Fintype.card B : ℝ) ≤ hsSq M := by
  rw [← hsSq_reindex e.symm M]
  let N := M.submatrix e.symm e.symm
  change (∑ b, hsSq (N.blockDiag b)) / (Fintype.card B : ℝ) ≤ hsSq N
  simp only [hsSq_eq_sum, Fintype.sum_prod_type_right, Fintype.card_prod, Nat.cast_mul,
    div_mul_eq_div_div, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (sum_le_sum fun b _ => sum_le_sum fun i _ => ?_) (by positivity)) (by positivity)
  exact single_le_sum (f := fun y => ∑ x, Complex.normSq (N (i,b) (x,y)))
    (fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _) (mem_univ b)

lemma Measurement.mass [DecidableEq K] [Nonempty K] {D : J → Matrix K K ℂ}
    (h : Measurement D) : HasSum (fun i => hsSq (D i)) (1 - loss D D) := by
  rw [loss]
  have hd := h.defect_sum.summable.hasSum
  have ht := ((trace_total h).sub hd).div_const (Fintype.card K : ℝ)
  rw [sub_div, div_self (by positivity)] at ht
  simpa only [hsSq, fun i => (h.positive i).isHermitian.isSelfAdjoint.star_eq, sub_mul,
    one_mul, trace_sub, Complex.sub_re, sub_sub_cancel] using ht

omit [DecidableEq B] in
/-- The defect of the larger measurement is bounded by the average
defect of its compressions. -/
theorem Compresses.defect [Nonempty K] [Nonempty B] [Nonempty L]
    [DecidableEq K] [DecidableEq L] {e : L ≃ K × B} {A : I → Matrix L L ℂ}
    {D : B → J → Matrix K K ℂ} (h : Compresses e A D)
    (ha : Measurement A) (hd : ∀ b, Measurement (D b)) :
    loss A A ≤ (∑ b, loss (D b) (D b)) / (Fintype.card B : ℝ) := by
  have hs (b : B) : HasSum (fun i => hsSq (slice e (A i) b)) (1 - loss (D b) (D b)) := by
    obtain ⟨σ, hσ⟩ := h b
    simp_rw [hσ]
    exact σ.hasSum_iff.mpr (hd b).mass
  have ht := hasSum_le (fun i => hsSq_slice e (A i))
    ((hasSum_sum (s := univ) (fun b _ => hs b)).div_const (Fintype.card B : ℝ)) ha.mass
  rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, sub_div,
    div_self (by positivity)] at ht
  linarith

end Mbl.TraceBasis
