module

public import Mbl.Counting.EnergySchmidtBlocks
public import Mbl.Counting.QuasimodeIntervals

/-!
# The uncertainty of the uncoupled energy controls the discarded blocks

Select the pairs of left and right energies whose sum lies within
radius r of the assigned energy. A residual estimate bounds the
Hilbert–Schmidt norm outside this strip. Inside it, any fixed right
outcome selects one closed interval for the left energy.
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
    {E r b : ℝ}

/-- The allowed right outcomes for each assigned left energy. -/
def strip (m : I → ℝ) (n : J → ℝ) (E r : ℝ) (i : I) :=
  univ.filter (fun j => |m i + n j - E| ≤ r)

/-- Matrix form of the uncoupled spectral residual. Here the right
projections already act on the column index by right multiplication. -/
def defect (P : I → Matrix L L ℂ) (Q : J → Matrix R R ℂ)
    (m : I → ℝ) (n : J → ℝ) (E : ℝ) (X : Matrix L R ℂ) :=
  charge P m * X + X * charge Q n - E • X

theorem defect_block (hp : Projective P) (hq : Projective Q)
    (m : I → ℝ) (n : J → ℝ) (E : ℝ) (X : Matrix L R ℂ) (i : I) (j : J) :
    P i * defect P Q m n E X * Q j =
      ((m i+n j-E : ℝ) : ℂ) • (P i * X * Q j) := by
  rw [defect,Matrix.mul_sub,Matrix.mul_add,Matrix.sub_mul,Matrix.add_mul,
    ← Matrix.mul_assoc (P i) (charge P m),charge_right hp,Matrix.smul_mul,
    Matrix.smul_mul,Matrix.mul_assoc (P i) (X * charge Q n),
    Matrix.mul_assoc X (charge Q n),charge_left hq,Matrix.mul_smul,Matrix.mul_smul,
    ← Matrix.mul_assoc (P i) X (Q j),Matrix.mul_smul,Matrix.smul_mul,
    Complex.coe_smul,sub_smul,add_smul]

omit [Fintype J] in
theorem restrict_pair (hp : Projective P) (hq : Projective Q)
    [DecidableEq J] (X : Matrix L R ℂ) (S : I → Finset J) (i : I) (j : J) :
    P i * restrictBlocks P Q X S * Q j =
      if j ∈ S i then P i * X * Q j else 0 := by
  rw [restrict_left hp,Matrix.mul_assoc (P i * X),subset_project hq]
  split_ifs
  · rfl
  · exact Matrix.mul_zero _

theorem split_frob (hp : Projective P) (hq : Projective Q) (X : Matrix L R ℂ) :
    frobSq X = ∑ i, ∑ j, frobSq (P i * X * Q j) := by
  simp only [right_partition hq,left_partition hp]

/-- Markov's inequality for the joint spectral partition, before using
any information about the largest Schmidt coefficient. -/
theorem strip_tail (hp : Projective P) (hq : Projective Q)
    (m : I → ℝ) (n : J → ℝ) (E : ℝ) (X : Matrix L R ℂ) (hr : 0 < r) :
    r^2 * frobSq (X - restrictBlocks P Q X (strip m n E r)) ≤
      frobSq (defect P Q m n E X) := by
  classical
  rw [split_frob hp hq,split_frob hp hq (defect P Q m n E X),Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [defect_block hp hq,frobSq_smul,Complex.norm_real,Real.norm_eq_abs,
    Matrix.mul_sub,Matrix.sub_mul,restrict_pair hp hq]
  split_ifs with h
  · rw [sub_self,show frobSq (0 : Matrix L R ℂ) = 0 by simp [frobSq],mul_zero]
    exact mul_nonneg (sq_nonneg _) (frobSq_nonneg _)
  · rw [sub_zero]
    have ht : r ≤ |m i+n j-E| := le_of_not_ge
      (fun hh => h (mem_filter.mpr ⟨mem_univ _,hh⟩))
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le ht 2) (frobSq_nonneg _)

variable [Nonempty R] [Nonempty J]

omit [Nonempty J] in
theorem strip_loss (hp : Projective P) (hq : Projective Q)
    (m : I → ℝ) (n : J → ℝ) (E : ℝ) (X : Matrix L R ℂ) (hr : 0 < r)
    (hb : 0 ≤ b) (hd : frobSq (defect P Q m n E X) ≤ b^2) :
    ‖X‖ - b/r ≤ ‖restrictBlocks P Q X (strip m n E r)‖ := by
  have h : ‖X - restrictBlocks P Q X (strip m n E r)‖ ≤ b/r := by
    rw [le_div_iff₀' hr]
    apply le_of_sq_le_sq _ hb
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left (opNorm_le_frob _) (sq_nonneg _)).trans
      ((strip_tail hp hq m n E X hr).trans hd)
  linarith [norm_sub_norm_le X (restrictBlocks P Q X (strip m n E r))]

omit [Nonempty R] [Nonempty J] in
theorem strip_probability [DecidableEq J] (hp : Projective P)
    (m : I → ℝ) (n : J → ℝ) (E r : ℝ)
    (U : Matrix (L × R) (L × R) ℂ) (k : L × R) (j : J) :
    compatible P (column U k) (strip m n E r) j =
      intervalProb (fun i => P i ⊗ₖ (1 : Matrix R R ℂ)) m U k (2*r) (E-n j-r) := by
  have ht (i : I) : j ∈ strip m n E r i ↔ E-n j-r ≤ m i ∧ m i ≤ E-n j-r+2*r := by
    rw [strip,mem_filter,abs_le]
    constructor
    · rintro ⟨_,h,h'⟩
      constructor <;> linarith
    · rintro ⟨h,h'⟩
      exact ⟨mem_univ _,by linarith,by linarith⟩
  simp only [compatible,intervalProb,sectorProb_left,projected_frob hp,ht]

/-- For every positive radius one of the strips determines a left
interval with at least this much probability. Taking the positive
part allows radii smaller than the residual scale as well. -/
theorem probability_of_defect (hp : Projective P) (hq : Projective Q)
    (m : I → ℝ) (n : J → ℝ) (E : ℝ)
    (U : Matrix (L × R) (L × R) ℂ) (k : L × R) (hr : 0 < r)
    (hb : 0 ≤ b) (hd : frobSq (defect P Q m n E (column U k)) ≤ b^2) :
    ∃ z : ℝ, max (‖column U k‖ - b/r) 0 ^2 ≤
      intervalProb (fun i => P i ⊗ₖ (1 : Matrix R R ℂ)) m U k (2*r) z := by
  classical
  obtain ⟨j,hj⟩ := some_compatible hp hq (column U k) (strip m n E r)
  rw [strip_probability hp] at hj
  exact ⟨_,(pow_le_pow_left₀ (le_max_right _ _)
    (max_le (strip_loss hp hq m n E _ hr hb hd) (norm_nonneg _)) 2).trans hj⟩

end Mbl.Counting.EnergySchmidt
