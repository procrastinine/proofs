module

public import Quench.Potts.MeanZero
public import Quench.Potts.RingSubspace

/-!
# Inversion as the partial trace on the mean-zero auxiliary space

The row weights obey just one polynomial relation. At each site the
constant line is invariant. Its eigenvalue is the equality indicator of
the two physical colours, so its contribution around the ring is the
identity on the configuration space.
-/

@[expose] public section
noncomputable section

open Finset Matrix
namespace Quench.Potts

variable {K C : Type*} [Field K] [CharZero K] [Fintype C] [DecidableEq C] {u r : K}

theorem projected_row (u r : K) (a b j : C) :
    ∑ k, projected u r a b j k = 0 := by
  by_cases hab : a = b
  · simp [projected, hab]
  simp only [projected, ite_eq_right hab, Matrix.of_apply, ← mul_sum, sum_add_distrib,
    sum_meanZero, mul_zero, add_zero]

theorem projected_col (u r : K) (a b k : C) :
    ∑ j, projected u r a b j k = 0 := by
  by_cases hab : a = b
  · simp [projected, hab]
  simp only [projected, ite_eq_right hab, Matrix.of_apply, ← sum_mul, ← mul_sum,
    sum_add_distrib, sum_meanZero, mul_zero, add_zero, zero_mul]

private def constantPart (u r : K) (a b k : C) : K :=
  if a = b then (if a = k then 1 + u + r else 0) + u * r else
    (1 + u + r) * (r * meanZero a k + u * meanZero b k)

private theorem constantPart_sum (h : u + r = -(Fintype.card C : K) * u * r) (a b : C) :
    ∑ k, constantPart u r a b k = if a = b then 1 else 0 := by
  by_cases hab : a = b
  · simp [constantPart, hab, sum_add_distrib, nsmul_eq_mul]
    linear_combination h
  · simp only [constantPart, ite_eq_right hab, ← mul_sum, sum_add_distrib,
      sum_meanZero, mul_zero, add_zero]

private theorem auxiliary_split (h : u + r = -(Fintype.card C : K) * u * r) (a b j k : C) :
    auxiliary u r a b j k = projected u r a b j k + constantPart u r a b k := by
  have : Nonempty C := ⟨a⟩
  have hq : (Fintype.card C : K) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  by_cases hab : a = b
  · subst b
    have hj : (1 + (Fintype.card C : K) * u * (if a = j then 1 else 0)) *
        (1 + (Fintype.card C : K) * r * (if a = j then 1 else 0)) = 1 := by
      by_cases e : a = j
      · simp only [ite_eq_left e, mul_one]
        linear_combination (Fintype.card C : K) * h
      · simp [e]
    simp only [auxiliary, projected, constantPart, Matrix.of_apply, ite_true, hj,
      one_mul, Matrix.zero_apply, zero_add]
    split <;> ring
  · have hj : (1 + (Fintype.card C : K) * u * (if a = j then 1 else 0)) *
        (1 + (Fintype.card C : K) * r * (if b = j then 1 else 0)) =
        (Fintype.card C : K) * (u * meanZero a j + r * meanZero b j) + (1+u+r) := by
      by_cases e : a = j
      · have f : b ≠ j := fun d => hab (e.trans d.symm)
        simp only [meanZero, ite_eq_left e, ite_eq_right f]
        field_simp
        ring
      · simp only [meanZero, ite_eq_right e]
        field_simp
        ring
    have hk : ((if a = k then 1 else 0) + u) * ((if b = k then 1 else 0) + r) =
        r * meanZero a k + u * meanZero b k := by
      by_cases e : a = k
      · have f : b ≠ k := fun d => hab (e.trans d.symm)
        simp only [meanZero, ite_eq_left e, ite_eq_right f]
        field_simp
        linear_combination h
      · simp only [meanZero, ite_eq_right e]
        field_simp
        linear_combination h
    simp only [auxiliary, projected, constantPart, Matrix.of_apply, ite_eq_right hab,
      hj]
    rw [mul_assoc, hk, add_mul]

/-- Multiplication by the projection onto the constant line. -/
def average (C : Type*) [Fintype C] : Matrix C C K :=
  Matrix.of fun _ _ => (Fintype.card C : K)⁻¹

theorem auxiliary_average (h : u + r = -(Fintype.card C : K) * u * r) (a b : C) :
    auxiliary u r a b * average C = (if a = b then (1 : K) else 0) • average C := by
  ext j k
  simp only [Matrix.mul_apply, average, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    ← sum_mul, auxiliary_split h, sum_add_distrib, projected_row, zero_add, constantPart_sum h]

theorem projected_average (u r : K) (a b : C) :
    projected u r a b * average C = 0 := by
  ext j k
  simp only [Matrix.mul_apply, average, Matrix.of_apply, ← sum_mul, projected_row,
    zero_mul, Matrix.zero_apply]

theorem auxiliary_projected (h : u + r = -(Fintype.card C : K) * u * r) (a b : C) :
    (1 - average C) * auxiliary u r a b = projected u r a b := by
  have : Nonempty C := ⟨a⟩
  rw [Matrix.sub_mul, Matrix.one_mul]
  ext j k
  simp only [Matrix.sub_apply, Matrix.mul_apply, average, Matrix.of_apply, ← mul_sum,
    auxiliary_split h, sum_add_distrib, projected_col, zero_add, sum_const, card_univ,
    nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul,
    add_sub_cancel_right]

omit [Fintype C] [CharZero K] in
theorem prod_eq_indicator {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → C) :
    (∏ i, (if a i = b i then (1 : K) else 0)) = if a = b then 1 else 0 := by
  by_cases hab : a = b
  · simp [hab]
  rw [ite_eq_right hab]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

/-- The inversion remainder on the full physical configuration space is the
trace of the product of projected blocks for any positive ring length. -/
theorem projected_trace {n : ℕ} (hn : 0 < n)
    (h : u + r = -(Fintype.card C : K) * u * r) (a b : Fin n → C) :
    ((transfer C (finRotate n) u)ᵀ * transfer C (finRotate n) r - 1) a b =
      (ringProduct fun i => projected u r (a i) (b i)).trace := by
  have : Nonempty C := ⟨a ⟨0, hn⟩⟩
  rw [Matrix.sub_apply, Matrix.one_apply, transfer_pair hn, ← prod_eq_indicator]
  apply ringProduct_quotient hn _ _ (average C) _
  · simp [Matrix.trace, average, nsmul_eq_mul]
  · exact fun i => auxiliary_average h (a i) (b i)
  · exact fun i => auxiliary_projected h (a i) (b i)
  · exact fun i => projected_average u r (a i) (b i)

end Quench.Potts
end
