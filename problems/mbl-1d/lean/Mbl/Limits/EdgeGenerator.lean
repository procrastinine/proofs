module

public import Mbl.Limits.EdgeStrings

/-!
# The closed system of edge commutators

The generator i[H,·] connects a string only to the strings with the
opposite final Pauli matrix on the same site or an adjacent site.
The open boundary is included in the identities.
-/

@[expose] public section

noncomputable section

namespace Mbl.Limits

open Filter MeasureTheory Finset Mbl.Memory Mbl.Memory.Ising Matrix
open scoped Topology Matrix.Norms.L2Operator

namespace Edge

variable {n i j : ℕ}

/-- Open transverse-field Ising Hamiltonian with arbitrary real couplings. -/
def H (n : ℕ) (h J : ℕ → ℝ) : Op n :=
  ∑ i ∈ range n, (h i • X n i + J i • bond n i)

/-- The left bond at 0 is absent. -/
def prev (J : ℕ → ℝ) (j : ℕ) := if j = 0 then 0 else J (j-1)

def gen (K M : Op n) := Complex.I • (K * M - M * K)

lemma H_hermitian (n : ℕ) (h J : ℕ → ℝ) : (H n h J).IsHermitian := by
  change star (H n h J) = _
  simp only [H, star_sum, star_add, star_smul, star_trivial,
    fun j => (X_hermitian n j).isSelfAdjoint.star_eq,
    fun j => (bond_hermitian n j).isSelfAdjoint.star_eq]

lemma gen_partner (K : Op n) (j : ℕ) : gen K (B n j) = C n j * K - K * C n j := by
  rw [gen, B, smul_mul_assoc, mul_smul_comm, ← smul_sub, smul_smul,
    Complex.I_mul_I, neg_one_smul, neg_sub]

lemma X_gen_A (n i j : ℕ) :
    gen (X n i) (A n j) = if j = i then (2 : ℝ) • B n j else 0 := by
  have he := string_X n j i j
  change A n j * X n i = if j = i then -(X n i * A n j) else X n i * A n j at he
  rw [gen, he]
  split
  · subst i
    rw [X_A, sub_neg_eq_add, smul_add, B, two_smul]
  · rw [sub_self, smul_zero]

lemma X_gen_B (n i j : ℕ) :
    gen (X n i) (B n j) = if j = i then -((2 : ℝ) • A n j) else 0 := by
  rw [gen_partner, C, string_X]
  split
  · subst i
    change -(X n j * C n j) - X n j * C n j = _
    rw [X_C, two_smul]
    abel
  · exact sub_self _

lemma bond_gen_A (hj : j < n) (i : ℕ) :
    gen (bond n i) (A n j) = if j = i+1 then -((2 : ℝ) • B n i) else 0 := by
  rw [gen, A, bond_string]
  split
  · subst j
    change Complex.I • (-(A n (i+1) * bond n i) - A n (i+1) * bond n i) = _
    rw [A_bond hj, smul_sub, smul_neg, two_smul, B]
    abel
  · rw [sub_self, smul_zero]

lemma bond_gen_B (hj : j < n) (i : ℕ) :
    gen (bond n i) (B n j) = if j = i then (2 : ℝ) • A n (j+1) else 0 := by
  rw [gen_partner, C, bond_string]
  simp only [Nat.succ_inj]
  split
  · subst i
    change C n j * bond n j - -(C n j * bond n j) = _
    rw [C_bond hj, sub_neg_eq_add, two_smul]
  · exact sub_self _

lemma H_gen (h J : ℕ → ℝ) (M : Op n) :
    gen (H n h J) M = (∑ i ∈ range n, h i • gen (X n i) M) +
      (∑ i ∈ range n, J i • gen (bond n i) M) := by
  simp only [gen, H, Finset.sum_mul, Finset.mul_sum, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, ← sum_sub_distrib, Finset.smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [smul_comm (h i) Complex.I, smul_comm (J i) Complex.I, smul_add, smul_sub]
  abel

/-- The derivative of the first string. -/
theorem gen_A (h J : ℕ → ℝ) (hj : j < n) :
    gen (H n h J) (A n j) =
      (2 : ℝ) • (h j • B n j - prev J j • B n (j-1)) := by
  rw [H_gen]
  simp_rw [X_gen_A, bond_gen_A hj, smul_ite, smul_zero]
  simp only [sum_ite_eq, mem_range, hj, ite_true]
  cases j with
  | zero => simp [prev, smul_comm (h 0) (2 : ℝ)]
  | succ k =>
    simp [prev, show k < n by omega, smul_comm (h (k+1)) (2 : ℝ),
      smul_comm (J k) (2 : ℝ), sub_eq_add_neg]

/-- The second string gives a difference of neighboring first strings. -/
theorem gen_B (h J : ℕ → ℝ) (hj : j < n) :
    gen (H n h J) (B n j) =
      (2 : ℝ) • (J j • A n (j+1) - h j • A n j) := by
  rw [H_gen]
  simp_rw [X_gen_B, bond_gen_B hj, smul_ite, smul_zero]
  simp [hj, smul_sub, smul_comm (J j) (2 : ℝ), smul_comm (h j) (2 : ℝ)]
  abel

end Edge

end Mbl.Limits
