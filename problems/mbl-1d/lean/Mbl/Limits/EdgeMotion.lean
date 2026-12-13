module

public import Mbl.Limits.EdgeGenerator

/-!
# Evolution of the edge amplitudes

Pair each time-evolved string with the leftmost spin in normalized
trace. Their real parts satisfy a closed system of real differential
equations. This construction applies directly to the Pauli matrices
of the finite open chain, with no spectral assumptions.
-/

@[expose] public section

noncomputable section

namespace Mbl.Limits

open Filter MeasureTheory Finset Mbl.Memory Mbl.Memory.Ising Matrix
open scoped Topology Matrix.Norms.L2Operator

namespace Edge

variable {n j : ℕ}

/-- A finite chain of amplitudes, extended by zero past the endpoint. -/
structure Motion (h J : ℕ → ℝ) (n : ℕ) where
  a : ℕ → ℝ → ℝ
  b : ℕ → ℝ → ℝ
  a_zero : ∀ j < n, a j 0 = if j = 0 then 1 else 0
  b_zero : ∀ j < n, b j 0 = 0
  a_stop : ∀ j, n ≤ j → ∀ t, a j t = 0
  b_stop : ∀ j, n ≤ j → ∀ t, b j t = 0
  da : ∀ j < n, ∀ t, HasDerivAt (a j)
    (2 * (h j * b j t - prev J j * b (j-1) t)) t
  db : ∀ j < n, ∀ t, HasDerivAt (b j)
    (2 * (J j * a (j+1) t - h j * a j t)) t

/-- Normalized real trace paired with the initial spin. -/
def pair (n : ℕ) : Op n →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (⟨⟨fun Y => (trace (Y * Z n 0)).re / (Fintype.card (Bits (Fin n)) : ℝ),
       by
         intro M N
         simp [add_mul, add_div]⟩, by
       intro c M
       simp [trace_smul, Complex.real_smul, mul_div_assoc]⟩ : Op n →ₗ[ℝ] ℝ)

lemma trace_string (n k : ℕ) (hj : j ≠ 0) :
    trace (left n k * Z n j * Z n 0) = 0 := by
  let M := left n k * Z n j * Z n 0
  have he : M * X n j = -(X n j * M) := by
    unfold M
    rw [Matrix.mul_assoc, ZX, ite_eq_right (Ne.symm hj), ← Matrix.mul_assoc,
      string_X, ite_eq_left rfl, neg_mul, Matrix.mul_assoc]
  have ht : trace M = -trace M := by
    calc
      _ = trace ((M * X n j) * X n j) := by rw [Matrix.mul_assoc, X_sq, mul_one]
      _ = -trace (X n j * (M * X n j)) := by
        nth_rw 1 [he]
        rw [neg_mul, Matrix.mul_assoc, trace_neg]
      _ = -trace M := by rw [trace_mul_comm, Matrix.mul_assoc, X_sq, mul_one]
  exact neg_eq_self.mp ht.symm

lemma pair_A (hj : j < n) : pair n (A n j) = if j = 0 then 1 else 0 := by
  have hn : 0 < n := by omega
  change (trace (A n j * Z n 0)).re / _ = _
  by_cases h : j = 0
  · subst j
    rw [A, left, one_mul, Z_sq hn, trace_one, Complex.natCast_re, div_self (by positivity),
      ite_eq_left rfl]
  · simp [A, h, trace_string _ _ h]

lemma pair_B (hj : j < n) : pair n (B n j) = 0 := by
  change (trace (B n j * Z n 0)).re / _ = _
  rw [B, smul_mul_assoc, trace_smul]
  by_cases h : j = 0
  · subst j
    have he : (trace (X n 0)).im = 0 := by
      have hz := congrArg Matrix.trace (X_hermitian n 0).eq
      rw [Matrix.trace_conjTranspose, Complex.star_def] at hz
      have hi := congrArg Complex.im hz
      rw [Complex.conj_im] at hi
      linarith
    simp [C, left, Matrix.mul_assoc, Z_sq hj, he]
  · simp [C, trace_string _ _ h]

lemma orbit_pair_deriv {K : Op n} (hk : K.IsHermitian) (M : Op n) (t : ℝ) :
    HasDerivAt (fun s => pair n (orbit K M s)) (pair n (orbit K (gen K M) t)) t :=
  (pair n).hasFDerivAt.comp_hasDerivAt t (mixedOrbit_hasDerivAt hk.isSelfAdjoint K M t)

lemma orbit_pair_combination (K M N : Op n) (s u t : ℝ) :
    pair n (orbit K ((2 : ℝ) • (s • M - u • N)) t) =
      2 * (s * pair n (orbit K M t) - u * pair n (orbit K N t)) := by
  simp only [orbit, mixedOrbit, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul,
    map_smul, map_sub, smul_eq_mul]

/-- The amplitudes of the actual finite-volume spin dynamics. -/
def motion (h J : ℕ → ℝ) (n : ℕ) : Motion h J n where
  a j t := pair n (orbit (H n h J) (A n j) t)
  b j t := pair n (orbit (H n h J) (B n j) t)
  a_zero _ hj := by rw [orbit_zero, pair_A hj]
  b_zero _ hj := by rw [orbit_zero, pair_B hj]
  a_stop _ hj _ := by simp [A_zero hj, orbit, mixedOrbit]
  b_stop _ hj _ := by simp [B_zero hj, orbit, mixedOrbit]
  da j hj t := by
    have hd := orbit_pair_deriv (H_hermitian n h J) (A n j) t
    rwa [gen_A h J hj, orbit_pair_combination] at hd
  db j hj t := by
    have hd := orbit_pair_deriv (H_hermitian n h J) (B n j) t
    rwa [gen_B h J hj, orbit_pair_combination] at hd

lemma edge_corr (h J : ℕ → ℝ) (n : ℕ) :
    (motion h J n).a 0 = corr (H n h J) (Z n 0) := by
  change (fun t => pair n (orbit (H n h J) (A n 0) t)) = _
  rw [A, left, one_mul]
  rfl

end Edge

end Mbl.Limits
