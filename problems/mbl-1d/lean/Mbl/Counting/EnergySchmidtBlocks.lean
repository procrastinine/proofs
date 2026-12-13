module

public import Mbl.Counting.EigenstateCharge
public import Mbl.Probability.Packet

/-!
# Restricting a coefficient matrix to selected spectral blocks

Suppose a state has coefficient matrix X between two finite Hilbert
spaces with projective measurements P and Q. For each left outcome i,
keep only the right outcomes in S i. The squared operator norm after
this restriction is bounded by the largest total left probability
compatible with any one right outcome. The argument treats arbitrary
degeneracies, and uses no information about Schmidt vectors.
-/

@[expose] public section
noncomputable section

namespace Mbl.Counting.EnergySchmidt

open Matrix Finset Mbl.TraceBasis Mbl.Memory Mbl.Localization.Entanglement
open Mbl.Probability.Packet
open scoped Matrix.Norms.L2Operator ComplexOrder MatrixOrder Kronecker

variable {L R I J : Type*} [Fintype L] [Fintype R] [Fintype I] [Fintype J]
    [DecidableEq L] [DecidableEq R]
    {P : I → Matrix L L ℂ} {Q : J → Matrix R R ℂ}

theorem transpose_projective (hq : Projective Q) : Projective (fun j => (Q j)ᵀ) := by
  refine ⟨Measurement.of_finite (fun j => (hq.positive j).transpose) ?_,?_,?_⟩
  · rw [← transpose_sum,sum_projections hq,transpose_one]
  · intro j
    rw [← transpose_mul,hq.idempotent]
  · intro i j h
    rw [← transpose_mul,hq.orthogonal _ _ h.symm,transpose_zero]

theorem vector_partition (hq : Projective Q) (v : R → ℂ) :
    ∑ j, size (Q j *ᵥ v)^2 = size v^2 := by
  have he (j : J) : star (Q j *ᵥ v) ⬝ᵥ (Q j *ᵥ v) = star v ⬝ᵥ (Q j *ᵥ v) := by
    rw [star_mulVec,(hq.positive j).isHermitian.eq,← dotProduct_mulVec,mulVec_mulVec,hq.idempotent]
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_pow,← dot_self,he]
  rw [← dotProduct_sum,← Matrix.sum_mulVec,sum_projections hq,one_mulVec]

omit [Fintype J] in
theorem project_subset [DecidableEq J] (hq : Projective Q) (S : Finset J) (j : J) :
    Q j * (∑ k ∈ S, Q k) = if j ∈ S then Q j else 0 := by
  rw [Matrix.mul_sum]
  by_cases h : j ∈ S
  · rw [ite_eq_left h,Finset.sum_eq_single_of_mem j h,hq.idempotent]
    exact fun i _ hij => hq.orthogonal _ _ hij.symm
  · rw [ite_eq_right h]
    exact sum_eq_zero fun i hi => hq.orthogonal _ _ (by rintro rfl; exact h hi)

omit [Fintype J] in
theorem subset_project [DecidableEq J] (hq : Projective Q) (S : Finset J) (j : J) :
    (∑ k ∈ S, Q k) * Q j = if j ∈ S then Q j else 0 := by
  have h := congrArg Matrix.conjTranspose (project_subset hq S j)
  simpa only [conjTranspose_mul,conjTranspose_sum,(hq.positive _).isHermitian.eq,
    apply_ite Matrix.conjTranspose,conjTranspose_zero] using h

theorem vector_subset (hq : Projective Q) (S : Finset J) (v : R → ℂ) :
    size ((∑ j ∈ S, Q j) *ᵥ v)^2 = ∑ j ∈ S, size (Q j *ᵥ v)^2 := by
  classical
  rw [← vector_partition hq]
  have he (j : J) : size (Q j *ᵥ (∑ k ∈ S, Q k) *ᵥ v)^2 =
      if j ∈ S then size (Q j *ᵥ v)^2 else 0 := by
    rw [mulVec_mulVec,project_subset hq]
    split_ifs
    · rfl
    · rw [zero_mulVec,size_sq]
      simp
  simp only [he,sum_ite_mem,univ_inter]

omit [Fintype I] [DecidableEq R] in
lemma projected_frob (hp : Projective P) (X : Matrix L R ℂ) (i : I) :
    frobSq (P i * X) = (trace (P i * (X * Xᴴ))).re := by
  rw [frobSq_eq,conjTranspose_mul,(hp.positive i).isHermitian.eq,
    Matrix.mul_assoc,← Matrix.mul_assoc (P i),hp.idempotent,trace_mul_comm,Matrix.mul_assoc]

omit [DecidableEq R] in
lemma left_partition (hp : Projective P) (X : Matrix L R ℂ) :
    ∑ i, frobSq (P i * X) = frobSq X := by
  simp only [projected_frob hp,← Complex.re_sum,← trace_sum,← Matrix.sum_mul,
    sum_projections hp,one_mul, frobSq_eq']

omit [DecidableEq L] in
lemma right_partition (hq : Projective Q) (X : Matrix L R ℂ) :
    ∑ j, frobSq (X * Q j) = frobSq X := by
  have he (j : J) : frobSq (X * Q j) = frobSq (Q j * Xᴴ) := by
    rw [frobSq_eq,frobSq_eq',conjTranspose_mul,conjTranspose_mul,
      (hq.positive j).isHermitian.eq,conjTranspose_conjTranspose]
  simp only [he,left_partition hq]
  rw [frobSq_eq',frobSq_eq X,conjTranspose_conjTranspose]

/-- Keeping a chosen collection of pairs of measurement outcomes. -/
def restrictBlocks (P : I → Matrix L L ℂ) (Q : J → Matrix R R ℂ)
    (X : Matrix L R ℂ) (S : I → Finset J) :=
  ∑ i, P i * X * (∑ j ∈ S i, Q j)

omit [Fintype J] [DecidableEq R] in
theorem restrict_left (hp : Projective P) (Q : J → Matrix R R ℂ)
    (X : Matrix L R ℂ) (S : I → Finset J) (i : I) :
    P i * restrictBlocks P Q X S = P i * X * (∑ j ∈ S i, Q j) := by
  rw [restrictBlocks,Matrix.mul_sum,Finset.sum_eq_single_of_mem i (mem_univ i)]
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hp.idempotent]
  · intro j _ h
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hp.orthogonal _ _ h.symm,Matrix.zero_mul,Matrix.zero_mul]

/-- For a given right outcome, the total initial probability of the
left outcomes kept opposite that outcome. -/
def compatible [DecidableEq J] (P : I → Matrix L L ℂ) (X : Matrix L R ℂ)
    (S : I → Finset J) (j : J) :=
  ∑ i ∈ univ.filter (fun i => j ∈ S i), frobSq (P i * X)

omit [Fintype J] [DecidableEq L] [DecidableEq R] in
lemma compatible_nonneg [DecidableEq J] (P : I → Matrix L L ℂ) (X : Matrix L R ℂ)
    (S : I → Finset J) (j : J) : 0 ≤ compatible P X S j :=
  sum_nonneg fun _ _ => frobSq_nonneg _

variable [DecidableEq J] [Nonempty R]

/-- The action of a restricted matrix is bounded by a weighted average
of the compatible probabilities, with weights supplied by the input. -/
theorem vector_bound (hp : Projective P) (hq : Projective Q)
    (X : Matrix L R ℂ) (S : I → Finset J) (v : R → ℂ) :
    size (restrictBlocks P Q X S *ᵥ v)^2 ≤
      ∑ j, compatible P X S j * size (Q j *ᵥ v)^2 := by
  have hi (i : I) : size (P i *ᵥ restrictBlocks P Q X S *ᵥ v)^2 ≤
      frobSq (P i * X) * (∑ j ∈ S i, size (Q j *ᵥ v)^2) := by
    rw [mulVec_mulVec,restrict_left hp,← mulVec_mulVec,← vector_subset hq]
    let w := (∑ j ∈ S i, Q j) *ᵥ v
    have ht : size ((P i * X) *ᵥ w) ≤ ‖P i * X‖ * size w :=
      l2_opNorm_mulVec (P i * X) (WithLp.toLp 2 w)
    refine (pow_le_pow_left₀ (size_nonneg _) ht 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (opNorm_le_frob _) (sq_nonneg _)
  rw [← vector_partition hp]
  refine le_trans (sum_le_sum (fun i _ => hi i)) (le_of_eq ?_)
  simp only [compatible,Finset.sum_mul,Finset.sum_filter,ite_mul,zero_mul]
  rw [sum_comm (f := fun j i => if j ∈ S i then frobSq (P i * X) * size (Q j *ᵥ v)^2 else 0)]
  simp only [← Finset.sum_filter, Finset.mul_sum]
  simp

theorem restriction_bound (hp : Projective P) (hq : Projective Q)
    (X : Matrix L R ℂ) (S : I → Finset J) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ j, compatible P X S j ≤ b) :
    ‖restrictBlocks P Q X S‖^2 ≤ b := by
  rw [← Real.le_sqrt (norm_nonneg _) hb, l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt hb]
  change size (restrictBlocks P Q X S *ᵥ v.ofLp)^2 ≤ b * size v.ofLp^2
  rw [← vector_partition hq v.ofLp,Finset.mul_sum]
  exact (vector_bound hp hq X S _).trans (sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (h j) (sq_nonneg _))

/-- One right outcome certifies a left probability at least the
largest squared singular value of the retained matrix. -/
theorem some_compatible [Nonempty J] (hp : Projective P) (hq : Projective Q)
    (X : Matrix L R ℂ) (S : I → Finset J) :
    ∃ j, ‖restrictBlocks P Q X S‖^2 ≤ compatible P X S j := by
  obtain ⟨j,_,hj⟩ := exists_max_image univ (compatible P X S) univ_nonempty
  exact ⟨j,restriction_bound hp hq X S (compatible_nonneg _ _ _ _) (fun k => hj k (mem_univ k))⟩

end Mbl.Counting.EnergySchmidt
