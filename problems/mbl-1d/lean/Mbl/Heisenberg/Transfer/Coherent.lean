module

public import Mbl.Heisenberg.Transfer.Count
public import Mbl.Heisenberg.Theorem

/-!
# Coherent transfer across a count gap

A projection onto a range of counts keeps all phases within that
range. The tilted norm controls the entire operator from one range
to a separated range, with no measurement of the initial count.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Transfer

open Matrix NormedSpace Mbl.Counting Mbl.Transport
open scoped Matrix.Norms.L2Operator

open scoped Classical in
/-- The orthogonal projection onto all configurations with left count in S. -/
def countProjection (Λ : Finset ℤ) (x : ℤ) (S : Set ℝ) : Op Λ :=
  diagonal (fun s => if count Λ x s ∈ S then 1 else 0)

def atLeast (Λ : Finset ℤ) (x : ℤ) (r : ℝ) : Op Λ := countProjection Λ x (Set.Ici r)

def atMost (Λ : Finset ℤ) (x : ℤ) (r : ℝ) : Op Λ := countProjection Λ x (Set.Iic r)

lemma countProjection_isStarProjection (Λ : Finset ℤ) (x : ℤ) (S : Set ℝ) :
    IsStarProjection (countProjection Λ x S) := by
  constructor
  · rw [IsIdempotentElem,countProjection,diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun _ => by split <;> simp)
  · rw [IsSelfAdjoint,countProjection]
    ext i j
    by_cases h : i = j
    · subst j
      simp
    · simp [h,Ne.symm h]

variable {Λ : Finset ℤ} {x : ℤ} {U : Op Λ} {a : ℝ}

/-- A uniform bound on the amplitude from an entire range of initial
counts into a range separated from it by at least a + u, in either direction. -/
def Coherent (x : ℤ) (U : Op Λ) (a : ℝ) : Prop :=
  ∀ r u : ℝ, 0 ≤ u →
    ‖atLeast Λ x (r+a+u) * U * atMost Λ x r‖ ≤ Real.exp (-u/2) ∧
    ‖atMost Λ x (r-(a+u)) * U * atLeast Λ x r‖ ≤ Real.exp (-u/2)

private lemma weighted_projection (Λ : Finset ℤ) (x : ℤ) (S : Set ℝ) (s b : ℝ)
    (hb : ∀ q ∈ S, s*q ≤ b) :
    ‖countProjection Λ x S * exp (s • left Λ x)‖ ≤ Real.exp b := by
  rw [exp_left,countProjection,diagonal_mul_diagonal,Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr fun i => ?_
  by_cases hi : count Λ x i ∈ S
  · rw [ite_eq_left hi,one_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (hb _ hi)
  · rw [ite_eq_right hi,zero_mul,norm_zero]
    exact (Real.exp_pos _).le

private lemma projection_weighted (Λ : Finset ℤ) (x : ℤ) (S : Set ℝ) (s b : ℝ)
    (hb : ∀ q ∈ S, s*q ≤ b) :
    ‖exp (s • left Λ x) * countProjection Λ x S‖ ≤ Real.exp b := by
  have he : exp (s • left Λ x) * countProjection Λ x S =
      countProjection Λ x S * exp (s • left Λ x) := by
    rw [exp_left,countProjection,diagonal_mul_diagonal,diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun _ => mul_comm _ _)
  rw [he]
  exact weighted_projection Λ x S s b hb

/-- A bound for any pair of count sets and any real exponential weight. -/
lemma projected_tilt_bound (S T : Set ℝ) (s b c : ℝ)
    (hs : ∀ q ∈ S, -s*q ≤ b) (ht : ∀ q ∈ T, s*q ≤ c)
    (hu : ‖tilt (left Λ x) U s‖ ≤ Real.exp a) :
    ‖countProjection Λ x S * U * countProjection Λ x T‖ ≤ Real.exp (b+a+c) := by
  have he : exp ((-s) • left Λ x) * tilt (left Λ x) U s * exp (s • left Λ x) = U := by
    have h := exp_tilt_cancel (left Λ x) (-s)
    rw [neg_neg] at h
    rw [tilt,← mul_assoc,← mul_assoc,h,one_mul,mul_assoc,h,mul_one]
  rw [← he,← mul_assoc,← mul_assoc,mul_assoc _ (exp (s • left Λ x)),
    Real.exp_add,Real.exp_add]
  refine (norm_mul_le _ _).trans (mul_le_mul ?_ (projection_weighted Λ x T s c ht)
    (norm_nonneg _) (by positivity))
  exact (norm_mul_le _ _).trans (mul_le_mul (weighted_projection Λ x S (-s) b hs)
    hu (norm_nonneg _) (Real.exp_pos _).le)

theorem coherent_of_tilt
    (ht : ∀ s : ℝ, |s| = 1/2 → ‖tilt (left Λ x) U s‖ ≤ Real.exp (a/2)) :
    Coherent x U a := by
  intro r u _
  constructor
  · refine (projected_tilt_bound (Set.Ici (r+a+u)) (Set.Iic r) (1/2)
      (-(r+a+u)/2) (r/2) ?_ ?_ (ht _ (by norm_num))).trans_eq ?_
    · intro q hq
      linarith [Set.mem_Ici.mp hq]
    · intro q hq
      linarith [Set.mem_Iic.mp hq]
    · congr 1
      ring
  · refine (projected_tilt_bound (Set.Iic (r-(a+u))) (Set.Ici r) (-1/2)
      ((r-(a+u))/2) (-r/2) ?_ ?_ (ht _ (by norm_num))).trans_eq ?_
    · intro q hq
      linarith [Set.mem_Iic.mp hq]
    · intro q hq
      linarith [Set.mem_Ici.mp hq]
    · congr 1
      ring

end Mbl.Heisenberg.Transfer
