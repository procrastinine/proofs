module

public import Quench.Matrices.GramSpectrum

/-!
# Length comparisons in an external field

A field on consecutive rows gives a positive semidefinite insertion.
The empty interval can be shortened at the cost of the leading root.
For a field on every row one can instead shorten by a fixed factor
at the cost of taking a bounded power of the shorter trace.
-/

@[expose] public section
noncomputable section

open Filter Topology Finset

namespace Quench.Heat

open Matrix
open scoped Classical

variable {X : Type*} [Fintype X] [DecidableEq X] {A Y : Matrix X X ℝ}
    {B Z : ℝ} {k j m L : ℕ}

namespace Gram

omit [DecidableEq X] in
theorem sandwich (h : Gram A) (D : Matrix X X ℝ) (hs : Dᵀ = D) :
    Gram (D * A * D) := by
  obtain ⟨J,_,U,rfl⟩ := h
  exact ⟨J, inferInstance, D * U, by rw [transpose_mul,hs]; simp only [Matrix.mul_assoc]⟩

theorem shorten_pair (h : Gram A) (hB : ∀ i, h.root i ≤ B)
    (g : Gram Y) (hk : k ≤ m) :
    trace (Y * A ^ m) ≤ B ^ (m-k) * trace (Y * A ^ k) := by
  rw [h.trace_eq, h.trace_eq (Y * A ^ k), mul_sum]
  refine sum_le_sum fun i _ => ?_
  simp only [← Matrix.mulVec_mulVec, eigen_power (h.eigen _), Matrix.mulVec_smul,
    dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (g.positive_form _)
  calc
    _ = h.root i ^ (m-k) * h.root i ^ k := by rw [← pow_add, Nat.sub_add_cancel hk]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h.root_nonneg i) (hB i) _)
      (pow_nonneg (h.root_nonneg i) _)

theorem extend_trace (h : Gram A) (hZ : 1 ≤ Z) (ht : trace (A ^ j) ≤ Z)
    (hj : j ≤ m) (hm : m ≤ L * j) : trace (A ^ m) ≤ Z ^ (L+1) := by
  rw [h.power_trace] at ht ⊢
  have hz : 0 ≤ Z := zero_le_one.trans hZ
  rw [pow_succ]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (pow_nonneg hz L))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hr := h.root_nonneg i
  have hs : h.root i ^ j ≤ Z :=
    (single_le_sum (f := fun i => h.root i ^ j)
      (fun k _ => pow_nonneg (h.root_nonneg k) _) hi).trans ht
  have hg : h.root i ^ (m-j) ≤ Z ^ L := by
    rcases le_total (h.root i) 1 with h₁|h₁
    · exact (pow_le_one₀ hr h₁).trans (one_le_pow₀ hZ)
    refine (pow_le_pow_right₀ h₁ ((Nat.sub_le m j).trans hm)).trans ?_
    rw [Nat.mul_comm, pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hr j) hs _
  simpa only [← pow_add, Nat.sub_add_cancel hj] using
    mul_le_mul_of_nonneg_right hg (pow_nonneg hr j)

end Gram

theorem field_factor (D A : Matrix X X ℝ) (j : ℕ) :
    (D ^ 2 * A) ^ (j+1) = D * (D * A * D) ^ j * D * A := by
  induction j with
  | zero => simp [sq]
  | succ j ih =>
    rw [pow_succ, ih, pow_succ (D * A * D)]
    simp only [sq, Matrix.mul_assoc]

theorem field_trace (D A : Matrix X X ℝ) (j : ℕ) :
    trace ((D ^ 2 * A) ^ j) = trace ((D * A * D) ^ j) := by
  cases j with
  | zero => simp
  | succ j =>
    rw [field_factor, pow_succ, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm D]
    simp only [Matrix.mul_assoc]

theorem Gram.shorten_field (h : Gram A) (hB : ∀ i, h.root i ≤ B)
    (D : Matrix X X ℝ) (hs : Dᵀ = D) (hj : 0 < j) (hk : j ≤ k) (hm : k ≤ m) :
    trace ((D ^ 2 * A) ^ j * A ^ (m-j)) ≤
      B ^ (m-k) * trace ((D ^ 2 * A) ^ j * A ^ (k-j)) := by
  cases j with
  | zero => omega
  | succ j =>
    rw [field_factor, Matrix.mul_assoc, Matrix.mul_assoc _ A (A ^ (k-_)),
      ← pow_succ', ← pow_succ']
    have he : m - (j+1) + 1 - (k - (j+1) + 1) = m-k := by omega
    rw [← he]
    exact h.shorten_pair hB (((h.sandwich D hs).pow j).sandwich D hs) (by omega)

end Quench.Heat
end
