module

public import Mbl.Memory.Locality
public import Mbl.Memory.Plateau

/-!
# Quantitative conservation from classical local gaps

At order zero the observable is a physical spin. At each successive order
we invert the classical commutator on the residual left by the preceding
order. The inversion is local and well defined on all nonzero entries.
Through order `k` the error of the dressed spin is geometric and its
commutator depends only on the final order.

-/

@[expose] public section

noncomputable section

namespace Mbl.Memory

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Ising

variable {I : Type*} [DecidableEq I] [Fintype I]

/-- The `r`th term of a dressed spin. -/
def layer (D : Bits I → ℝ) (V : I → ℝ) (j : I) :
    ℕ → Matrix (Bits I) (Bits I) ℂ
  | 0 => siteZ j
  | r + 1 => correction D V (layer D V j r)

/-- The spin with corrections through order `k`. -/
def truncation (D : Bits I → ℝ) (V : I → ℝ) (j : I) (k : ℕ) :
    Matrix (Bits I) (Bits I) ℂ :=
  ∑ r ∈ Finset.range (k + 1), layer D V j r

theorem layer_symm (D : Bits I → ℝ) (V : I → ℝ) (j : I) (r : ℕ) :
    (layer D V j r).IsSymm := by
  induction r with
  | zero => exact siteZ_symm j
  | succ r ih => exact correction_symm D V ih

theorem layer_hermitian (D : Bits I → ℝ) (V : I → ℝ) (j : I) (r : ℕ) :
    (layer D V j r).IsHermitian := by
  induction r with
  | zero => exact siteZ_hermitian j
  | succ r ih => exact correction_hermitian D V ih

theorem truncation_zero (D : Bits I → ℝ) (V : I → ℝ) (j : I) :
    truncation D V j 0 = siteZ j := by simp [truncation, layer]

theorem truncation_succ (D : Bits I → ℝ) (V : I → ℝ) (j : I) (r : ℕ) :
    truncation D V j (r + 1) = truncation D V j r + layer D V j (r + 1) :=
  Finset.sum_range_succ _ _

theorem truncation_hermitian (D : Bits I → ℝ) (V : I → ℝ) (j : I) (k : ℕ) :
    (truncation D V j k).IsHermitian := by
  induction k with
  | zero => rw [truncation_zero]; exact siteZ_hermitian j
  | succ r ih => rw [truncation_succ]; exact ih.add (layer_hermitian D V j _)

/-- A sequence of nested supports together with local bounds. No spectral
condition is placed on the Hamiltonian with transverse fields. -/
structure Control (D : Bits I → ℝ) (V : I → ℝ) (j : I) (B : ℕ → Finset I)
    (k : ℕ) (M δ a : ℝ) : Prop where
  start : j ∈ B 0
  nested : Monotone B
  spread : ∀ r < k, Spread D V (B r) (B (r + 1))
  gap : ∀ r < k, Gap D (B r) δ
  mass : ∑ i ∈ B k, |V i| ≤ M
  positive : 0 < δ
  nonnegative : 0 ≤ a
  small : 2 * M ≤ a * δ

variable {D : Bits I → ℝ} {V : I → ℝ} {j : I} {B : ℕ → Finset I} {k r : ℕ} {M δ a : ℝ}

omit [Fintype I] in
theorem Local.add {S : Finset I} {A C : Matrix (Bits I) (Bits I) ℂ}
    (hA : Local V S A) (hC : Local V S C) : Local V S (A + C) where
  support x y h := by
    by_cases he : A x y = 0
    · exact hC.support x y (by simpa [Matrix.add_apply, he] using h)
    · exact hA.support x y he
  fixed i hv hi x y := by
    simp only [Matrix.add_apply, hA.fixed i hv hi, hC.fixed i hv hi]

namespace Control

variable (h : Control D V j B k M δ a)
include h

omit [Fintype I] in
theorem mass_le (hr : r ≤ k) : ∑ i ∈ B r, |V i| ≤ M :=
  (Finset.sum_le_sum_of_subset_of_nonneg (h.nested hr) fun _ _ _ => abs_nonneg _).trans h.mass

omit [Fintype I] in
theorem mass_nonneg : 0 ≤ M := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans h.mass

theorem layer_local (hr : r ≤ k) : Local V (B r) (layer D V j r) := by
  induction r with
  | zero => exact siteZ_local h.start V
  | succ n ih =>
    exact (ih (Nat.le_of_succ_le hr)).correction_local (h.nested (Nat.le_succ n)) (h.spread n hr)

theorem layer_rows (hr : r ≤ k) : Rows (layer D V j r) (a ^ r) := by
  induction r with
  | zero => rw [pow_zero]; exact siteZ_rows j
  | succ n ih =>
    have hn := Nat.le_of_succ_le hr
    rw [pow_succ']
    exact (h.layer_local hn).correction_rows (pow_nonneg h.nonnegative n) (ih hn)
      (h.mass_le hn) h.positive (h.gap n hr) h.small

/-- The correction at order `r` has operator norm at most `a^r`. -/
theorem layer_bound (hr : r ≤ k) : ‖layer D V j r‖ ≤ a ^ r :=
  (h.layer_rows hr).opNorm (pow_nonneg h.nonnegative _) (layer_hermitian _ _ _ _)

/-- The lower orders cancel exactly in the commutator. -/
theorem telescope (hr : r ≤ k) :
    hamiltonian D V * truncation D V j r - truncation D V j r * hamiltonian D V =
      -drive V (layer D V j r) := by
  induction r with
  | zero =>
    have he : realDiag D * siteZ j = siteZ j * realDiag D := by
      simp only [siteZ, realDiag, Matrix.diagonal_mul_diagonal, mul_comm]
    rw [truncation_zero, layer, drive, hamiltonian, add_mul, mul_add, he]
    abel
  | succ n ih =>
    have hn := Nat.le_of_succ_le hr
    have hc : realDiag D * layer D V j (n + 1) - layer D V j (n + 1) * realDiag D =
        drive V (layer D V j n) :=
      correction_identity h.positive (h.gap n hr) (h.layer_local hn) (layer_symm _ _ _ _)
    have he := ih hn
    rw [truncation_succ, mul_add, add_mul, add_sub_add_comm, he]
    rw [hamiltonian, add_mul, mul_add, add_sub_add_comm, hc]
    unfold drive
    abel

/-- The remainder is exponentially small in the number of steps if `a < 1`. -/
theorem commutator_bound :
    ‖hamiltonian D V * truncation D V j k - truncation D V j k * hamiltonian D V‖ ≤
      2 * M * a ^ k := by
  rw [h.telescope le_rfl, norm_neg]
  exact (h.layer_local le_rfl).drive_opNorm (pow_nonneg h.nonnegative _)
    (h.layer_rows le_rfl) h.mass (layer_hermitian _ _ _ _)

/-- The total change of the spin stays small with no factor of the volume. -/
theorem distance_bound (ha : a < 1) :
    ‖siteZ j - truncation D V j k‖ ≤ a / (1 - a) := by
  rw [norm_sub_rev, truncation, Finset.sum_range_succ', layer, add_sub_cancel_right]
  calc
    _ ≤ ∑ r ∈ Finset.range k, ‖layer D V j (r + 1)‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ Finset.range k, a ^ (r + 1) := Finset.sum_le_sum fun _ hr =>
      h.layer_bound (Finset.mem_range.mp hr)
    _ ≤ a / (1 - a) := by
      simp only [pow_succ, ← Finset.sum_mul]
      rw [le_div_iff₀ (sub_pos.mpr ha), mul_right_comm, geom_sum_mul_neg]
      exact (mul_le_mul_of_nonneg_right
        (sub_le_self _ (pow_nonneg h.nonnegative _)) h.nonnegative).trans_eq (one_mul _)

/-- Uniform in the states and in the transverse fields outside the final region. -/
theorem motion (ha : a < 1) (t : ℝ) :
    ‖orbit (hamiltonian D V) (siteZ j) t - siteZ j‖ ≤
      2 * (a / (1 - a)) + |t| * (2 * M * a ^ k) := by
  refine (motion_le (hamiltonian_hermitian D V).isSelfAdjoint _ (truncation D V j k) t).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left (h.distance_bound ha) (by norm_num))
    (mul_le_mul_of_nonneg_left h.commutator_bound (abs_nonneg _))

/-- Squared error for the infinite-temperature autocorrelation. -/
theorem memory (ha : a < 1) (t : ℝ) :
    1 - corr (hamiltonian D V) (siteZ j) t ≤
      (2 * (a / (1 - a)) + |t| * (2 * M * a ^ k)) ^ 2 / 2 := by
  rw [corr_deficit_eq (hamiltonian_hermitian D V) (siteZ_hermitian j) (siteZ_sq j)]
  exact div_le_div_of_nonneg_right ((hsSq_le_sq_opNorm _).trans
    (pow_le_pow_left₀ (norm_nonneg _) (h.motion ha t) 2)) (by norm_num)

theorem truncation_local (hr : r ≤ k) : Local V (B r) (truncation D V j r) := by
  induction r with
  | zero =>
    rw [truncation_zero]
    exact siteZ_local h.start V
  | succ n ih =>
    rw [truncation_succ]
    exact ((ih (Nat.le_of_succ_le hr)).mono (h.nested (Nat.le_succ n))).add (h.layer_local hr)

end Control

end Ising
end Mbl.Memory
