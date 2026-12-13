module

public import Monitored.Exterior

/-!
# Removing a nearly rank-one passage

A column picked with probability proportional to its squared norm
gives a rank-one approximation by projection. The mean residual is
controlled by the matrix of two-by-two minors. We use a minimizing
column, which also gives a measurable choice at repeated singular
values.
-/

@[expose] public section
noncomputable section

open Finset
open scoped ComplexConjugate

namespace Monitored

variable {I J : Type*} [Fintype I] [Fintype J]

def coefficient (M : Matrix I J ℂ) (k j : J) : ℂ :=
  (M.conjTranspose * M) k j / (colMass M k : ℂ)

def projectColumn (M : Matrix I J ℂ) (k : J) : Matrix I J ℂ :=
  Matrix.vecMulVec (fun i => M i k) (coefficient M k)

theorem projectColumn_rank (M : Matrix I J ℂ) (k : J) :
    (projectColumn M k).rank ≤ 1 := Matrix.rank_vecMulVec_le _ _

omit [Fintype J] in
theorem coefficient_mul (M : Matrix I J ℂ) (k j : J) :
    coefficient M k j * (colMass M k : ℂ) = (M.conjTranspose * M) k j := by
  by_cases h : colMass M k = 0
  · have hz (i : I) : M i k = 0 := by
      exact Complex.normSq_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
        (fun i _ => Complex.normSq_nonneg (M i k))).mp h i (mem_univ _))
    simp [h, Matrix.mul_apply, hz]
  exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr h)

omit [Fintype J] in
theorem colMass_projectColumn (M : Matrix I J ℂ) (k j : J) :
    colMass (projectColumn M k) j = colMass M k * Complex.normSq (coefficient M k j) := by
  simp [colMass, projectColumn, Matrix.vecMulVec, sum_mul]

omit [Fintype J] in
theorem projection_orthogonal (M : Matrix I J ℂ) (k j : J) :
    (M.conjTranspose * projectColumn M k) j j =
      ((projectColumn M k).conjTranspose * projectColumn M k) j j := by
  have h : (M.conjTranspose * projectColumn M k) j j =
      (M.conjTranspose * M) j k * coefficient M k j := by
    simp [projectColumn, Matrix.vecMulVec, Matrix.mul_apply, sum_mul, mul_assoc]
  rw [h, ← colMass_eq, colMass_projectColumn, Complex.ofReal_mul,
    Complex.normSq_eq_conj_mul_self, ← gram_symm M k j, ← coefficient_mul M k j,
    map_mul, Complex.conj_ofReal]
  ring

omit [Fintype J] in
theorem pythagoras_column (M : Matrix I J ℂ) (k j : J) :
    colMass (M - projectColumn M k) j + colMass (projectColumn M k) j = colMass M j := by
  let P := projectColumn M k
  have h₁ : (M.conjTranspose * P) j j = (P.conjTranspose * P) j j :=
    projection_orthogonal M k j
  have h₃ : (P.conjTranspose * M) j j = (P.conjTranspose * P) j j := by
    have h := congrArg (conj : ℂ → ℂ) h₁
    simpa [Matrix.mul_apply, mul_comm] using h
  change colMass (M - P) j + colMass P j = _
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, colMass_eq, colMass_eq, colMass_eq, Matrix.conjTranspose_sub,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
  simp [h₁, h₃]

theorem pythagoras (M : Matrix I J ℂ) (k : J) :
    mass (M - projectColumn M k) + mass (projectColumn M k) = mass M := by
  unfold mass
  rw [← sum_add_distrib]
  exact sum_congr rfl fun j _ => pythagoras_column M k j

theorem projectColumn_mass (M : Matrix I J ℂ) (k : J) :
    mass (projectColumn M k) ≤ mass M := by
  linarith [pythagoras M k, mass_nonneg (M - projectColumn M k)]

theorem captured (M : Matrix I J ℂ) (k : J) :
    colMass M k * mass (projectColumn M k) = colMass (M.conjTranspose * M) k := by
  unfold mass
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  change colMass M k * colMass (projectColumn M k) j =
    Complex.normSq ((M.conjTranspose * M) j k)
  rw [colMass_projectColumn, ← gram_symm M k j, Complex.normSq_conj,
    ← coefficient_mul M k j, Complex.normSq_mul]
  simp
  ring

variable [LinearOrder I] [LinearOrder J]

theorem weighted_residual (M : Matrix I J ℂ) :
    ∑ k, colMass M k * mass (M - projectColumn M k) = 2 * mass (wedge M) := by
  have h (k : J) : mass (M - projectColumn M k) = mass M - mass (projectColumn M k) :=
    eq_sub_of_add_eq (pythagoras M k)
  simp only [h, mul_sub, captured, sum_sub_distrib, ← sum_mul, wedge_mass_identity]
  rw [sq]
  rfl

omit [LinearOrder I] [LinearOrder J] in
theorem mass_continuous : Continuous (mass (I := I) (J := J)) := by
  unfold mass
  fun_prop

omit [LinearOrder I] [LinearOrder J] in
theorem projectColumn_measurable (k : J) :
    Measurable (fun M : Matrix I J ℂ => projectColumn M k) := by
  apply Measurable.of_eval_matrix
  intro i j
  have h₁ : Continuous (fun M : Matrix I J ℂ => (M.conjTranspose * M) k j) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    fun_prop
  have h₂ : Continuous (fun M : Matrix I J ℂ => (colMass M k : ℂ)) := by
    unfold colMass
    fun_prop
  exact Matrix.measurable_apply.mul (h₁.measurable.div h₂.measurable)

variable [Nonempty J]

theorem good_column (M : Matrix I J ℂ) :
    ∃ k, mass (M - projectColumn M k) ^ 2 ≤ 2 * mass (wedge M) := by
  obtain ⟨k, _, hk⟩ :=
    exists_min_image univ (fun k => mass (M - projectColumn M k)) univ_nonempty
  refine ⟨k, ?_⟩
  calc
    _ ≤ mass M * mass (M - projectColumn M k) := by
      rw [sq]
      refine mul_le_mul_of_nonneg_right ?_ (mass_nonneg _)
      linarith [pythagoras M k, mass_nonneg (projectColumn M k)]
    _ ≤ 2 * mass (wedge M) := by
      rw [← weighted_residual, show mass M = ∑ j, colMass M j from rfl, sum_mul]
      exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hk j hj) (colMass_nonneg M j)

/-- A measurable rank-one replacement with a bound on the residual.
The same construction applies to rectangular matrices. -/
theorem compression_exists :
    ∃ P : Matrix I J ℂ → Matrix I J ℂ, Measurable P ∧ ∀ M,
      (P M).rank ≤ 1 ∧ mass (P M) ≤ mass M ∧
        mass (M - P M) ^ 2 ≤ 2 * mass (wedge M) := by
  classical
  obtain ⟨u, hu⟩ := exists_surjective_nat J
  let p (n : ℕ) (M : Matrix I J ℂ) :=
    mass (M - projectColumn M (u n)) ^ 2 ≤ 2 * mass (wedge M)
  have hp (M : Matrix I J ℂ) : ∃ n, p n M := by
    obtain ⟨k, hk⟩ := good_column M
    obtain ⟨n, rfl⟩ := hu k
    exact ⟨n, hk⟩
  refine ⟨fun M => projectColumn M (u (Nat.find (hp M))), ?_, fun M =>
    ⟨projectColumn_rank _ _, projectColumn_mass _ _, Nat.find_spec (hp M)⟩⟩
  refine Measurable.find (p := p) (fun n => projectColumn_measurable (u n)) ?_ hp
  intro n
  have hw : Continuous (fun M : Matrix I J ℂ => 2 * mass (wedge M)) := by
    unfold wedge mass
    simp only [Matrix.of_apply]
    fun_prop
  have hs : Measurable (fun M : Matrix I J ℂ => M - projectColumn M (u n)) := by
    exact Measurable.of_eval_matrix _ fun i j =>
      Matrix.measurable_apply.sub (Measurable.eval_matrix (projectColumn_measurable _))
  exact measurableSet_le ((mass_continuous.measurable.comp hs).pow_const 2) hw.measurable

end Monitored
