module

public import Mbl.LateTime.PairTrace

/-!
# The exact tracial limit of the squared commutator

The limit is twice the average product of the two eigenstate
variances, plus two nonnegative transition sums. The variance term is
therefore a lower bound even when neither observable has vanishing
diagonal.
-/

@[expose] public section
noncomputable section

open Matrix Finset Filter
open scoped Topology Matrix.Norms.L2Operator

namespace Mbl.LateTime

open Memory

variable {ι : Type*} [Fintype ι] {X Y : Matrix ι ι ℂ}

/-- Real part of the normalized trace. -/
def normalizedTrace (X : Matrix ι ι ℂ) := X.trace.re / (Fintype.card ι : ℝ)

/-- Variance of a Hermitian observable in one basis vector. -/
def variance (X : Matrix ι ι ℂ) (i : ι) := secondMoment X i - expectation X i ^ 2

def varianceProduct (X Y : Matrix ι ι ℂ) :=
  (∑ i, variance X i * variance Y i) / (Fintype.card ι : ℝ)

lemma variance_sum (X Y : Matrix ι ι ℂ) :
    ∑ i, variance X i * variance Y i =
      (∑ i, secondMoment X i * secondMoment Y i) -
      (∑ i, expectation X i ^ 2 * secondMoment Y i) -
      (∑ i, expectation Y i ^ 2 * secondMoment X i) + diagonalMoment X Y := by
  rw [diagonalMoment, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by unfold variance; ring

theorem variance_nonneg (hX : X.IsHermitian) (i : ι) : 0 ≤ variance X i := by
  rw [variance, ← diagonal_square hX]
  exact sub_nonneg.mpr (single_le_sum (f := fun j => Complex.normSq (X i j))
    (fun _ _ => Complex.normSq_nonneg _) (mem_univ i))

variable [DecidableEq ι] {H U A B : Matrix ι ι ℂ} {E : ι → ℝ}

theorem variance_sign (hX : X.IsHermitian) (hx : X * X = 1) (i : ι) :
    variance X i = 1 - expectation X i ^ 2 := by
  rw [variance]
  exact congrArg (fun y => y - expectation X i ^ 2) (row_probability hX hx i)

theorem HasMean.normalizedTrace {F : ℝ → Matrix ι ι ℂ} (h : HasMean F X) :
    HasMean (fun t => normalizedTrace (F t)) (normalizedTrace X) := by
  let tr := (Matrix.traceLinearMap ι ℝ ℂ).toContinuousLinearMap
  have hh := (h.map tr).map Complex.reCLM
  unfold Mbl.LateTime.normalizedTrace
  simp_rw [div_eq_mul_inv]
  exact hh.mul_const ((Fintype.card ι : ℝ)⁻¹)

lemma coords_square (hU : U ∈ unitary (Matrix ι ι ℂ)) (ha : A * A = 1) :
    coords U A * coords U A = 1 := by rw [← coords_mul hU, ha, coords_one hU]

def limitingTrace (U A B : Matrix ι ι ℂ) :=
  ((∑ i, secondMoment (coords U A) i * secondMoment (coords U B) i) / (Fintype.card ι : ℝ) -
      normalizedTrace (pairProduct U A B)) * 2

lemma square_trace (X : Matrix ι ι ℂ) :
    (trace (squareFromProduct X)).re = 2 * (Fintype.card ι : ℝ) - 2 * X.trace.re := by
  simp only [squareFromProduct, trace_sub, trace_add, trace_one,
    star_eq_conjTranspose, trace_conjTranspose, Complex.sub_re, Complex.add_re,
    Complex.natCast_re, Complex.star_def, Complex.conj_re]
  ring

/-- Exact decomposition into a variance contribution and two
nonnegative corrections, with no error term. -/
theorem trace_identity (hU : U ∈ unitary (Matrix ι ι ℂ))
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    limitingTrace U A B =
      2 * varianceProduct (coords U A) (coords U B) +
        (variation (coords U A) (coords U B) + variation (coords U B) (coords U A)) /
          (Fintype.card ι : ℝ) := by
  rw [limitingTrace, normalizedTrace, pairProduct_trace hU hA hB,
    varianceProduct, variance_sum, ← mul_div_assoc, ← add_div, ← sub_div, div_mul_eq_mul_div]
  congr 1
  linarith only [transition_variation (coords U A) (coords_hermitian U hB),
    transition_variation (coords U B) (coords_hermitian U hA)]

theorem trace_lower (hU : U ∈ unitary (Matrix ι ι ℂ))
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    2 * varianceProduct (coords U A) (coords U B) ≤ limitingTrace U A B := by
  rw [trace_identity hU hA hB]
  exact le_add_of_nonneg_right (div_nonneg (add_nonneg (variation_nonneg _ _)
    (variation_nonneg _ _)) (by positivity))

theorem trace_lower_uniform [Nonempty ι] (hU : U ∈ unitary (Matrix ι ι ℂ))
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    {a b : ℝ} (hab : ∀ i, a * b ≤ variance (coords U A) i * variance (coords U B) i) :
    2 * (a*b) ≤ limitingTrace U A B := by
  refine le_trans ?_ (trace_lower hU hA hB)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [varianceProduct, le_div_iff₀ (by positivity)]
  simpa only [sum_const, card_univ, nsmul_eq_mul, mul_comm (a*b)] using
    sum_le_sum (s := univ) fun i _ => hab i

omit [DecidableEq ι] in
lemma resonant_trace (h : Function.Injective E) (X Y : Matrix ι ι ℂ) :
    trace (resonantPart E X Y X) = ∑ k, (X * X) k k * Y k k := by
  have he (i j k) : E i + E k = E j + E i ↔ j = k := by
    rw [add_comm (E i), add_left_inj, h.eq_iff, eq_comm]
  simp only [trace, diag_apply, resonantPart, of_apply]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_apply, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem k (mem_univ _), ite_eq_left (add_comm _ _)]
  · ring
  · intro j _ hj
    exact ite_eq_right (mt (he i j k).mp hj)

lemma ordered_trace (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (h : Function.Injective E) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    HasMean (fun t => normalizedTrace (orbit H A t * (B * B) * orbit H A t))
      ((∑ i, secondMoment (coords U A) i * secondMoment (coords U B) i) / (Fintype.card ι : ℝ)) := by
  have hm := (product_mean hU hE A (B * B) A).normalizedTrace
  have ht : normalizedTrace (coords (star U)
      (resonantPart E (coords U A) (coords U (B * B)) (coords U A))) =
      (∑ i, secondMoment (coords U A) i * secondMoment (coords U B) i) / (Fintype.card ι : ℝ) := by
    rw [normalizedTrace, coords_trace (Unitary.star_mem hU), resonant_trace h, coords_mul hU,
      Complex.re_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [← secondMoment_eq (coords_hermitian U hA), ← secondMoment_eq (coords_hermitian U hB),
      ← Complex.ofReal_mul, Complex.ofReal_re]
  rwa [ht] at hm

omit [DecidableEq ι] in
lemma commutator_trace_eq (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    hsSq (X * Y - Y * X) =
      (normalizedTrace (X * (Y * Y) * X) - normalizedTrace (X * Y * X * Y)) * 2 := by
  have ht : trace (Y * X * (Y * X)) = trace (X * Y * X * Y) := by
    rw [← Matrix.mul_assoc, trace_mul_comm _ X]
    simp only [Matrix.mul_assoc]
  have hu : trace (Y * X * (X * Y)) = trace (X * (Y * Y) * X) := by
    rw [trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [hsSq, star_sub, star_mul, star_mul, hX.star_eq, hY.star_eq,
    sub_mul,mul_sub,mul_sub,trace_sub,trace_sub,trace_sub,ht,hu]
  simp only [normalizedTrace, Complex.sub_re, Matrix.mul_assoc]
  ring

/-- The observable in this average is the normalized squared
Hilbert–Schmidt norm at the actual time t. -/
theorem commutator_trace_on (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (hs : Function.Injective E) (h : NonresonantOn E (coords U A) (coords U B) (coords U A))
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    HasMean (fun t => hsSq (orbit H A t * B - B * orbit H A t)) (limitingTrace U A B) := by
  have ht := ((ordered_trace hU hE hs hA hB).sub (otoc_mean_on hU hE h).normalizedTrace).mul_const 2
  simp_rw [fun t => commutator_trace_eq (orbit_hermitian H hA t) hB]
  exact ht

theorem commutator_trace (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (h : Nonresonant E) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    HasMean (fun t => hsSq (orbit H A t * B - B * orbit H A t)) (limitingTrace U A B) :=
  commutator_trace_on hU hE h.injective (h.on _ _ _) hA hB

theorem commutator_trace_lower (hU : U ∈ unitary (Matrix ι ι ℂ)) (hE : coords U H = realDiag E)
    (h : Nonresonant E) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ∃ L, HasMean (fun t => hsSq (orbit H A t * B - B * orbit H A t)) L ∧
      2 * varianceProduct (coords U A) (coords U B) ≤ L :=
  ⟨_,commutator_trace hU hE h hA hB, trace_lower hU hA hB⟩

end Mbl.LateTime
