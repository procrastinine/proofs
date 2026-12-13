module

public import Mbl.Heisenberg.Rotation.LocalCurrent

/-!
# A corrected up-spin count from a classical gap

To correct the count at a bond, divide its commutator with the exchange
by the field energy differences. Iterating m times requires a gap on
only the 2m sites around the bond. The uncorrected count may have a norm
as large as the whole volume. The estimates start at the first
commutator and avoid that norm entirely.
-/

@[expose] public section
noncomputable section

namespace Mbl.Heisenberg.Rotation

open Matrix Finset Mbl.Memory
open scoped Matrix.Norms.L2Operator

variable {Λ I : Finset ℤ} {x : ℤ} {m r : ℕ} {W δ a : ℝ} {ω : ℤ → ℝ}

private lemma skew_entry {V A : Op Λ} (hv : V.IsSymm) (ha : A.IsSymm) (s t : Config Λ) :
    ProductSystem.residual V A t s = -ProductSystem.residual V A s t := by
  have he : (ProductSystem.residual V A)ᵀ = -ProductSystem.residual V A := by
    rw [ProductSystem.residual, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.transpose_mul, ha.eq, hv.eq, neg_sub]
  exact congrArg (fun B : Op Λ => B s t) he

def correction (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (x : ℤ) (r : ℕ) : Op Λ :=
  ProductSystem.layer (σ := fun _ : ↥Λ => Bool) (energy Λ W ω) (bonds Λ) (count Λ x) r

lemma correction_zero (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (x : ℤ) :
    correction Λ W ω x 0 = left Λ x := rfl

lemma correction_succ (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (x : ℤ) (r : ℕ) :
    correction Λ W ω x (r+1) =
      ProductSystem.divide (σ := fun _ : ↥Λ => Bool) (energy Λ W ω)
        (ProductSystem.residual (bonds Λ) (correction Λ W ω x r)) := rfl

lemma correction_hermitian (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (x : ℤ) (r : ℕ) :
    (correction Λ W ω x r).IsHermitian :=
  ProductSystem.layer_hermitian (σ := fun _ : ↥Λ => Bool) _ (bonds_hermitian Λ) _ _

lemma correction_symm (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (x : ℤ) (r : ℕ) :
    (correction Λ W ω x r).IsSymm := by
  induction r with
  | zero => exact Matrix.diagonal_transpose _
  | succ r ih =>
    refine Matrix.IsSymm.ext fun s t => ?_
    simp only [correction_succ, ProductSystem.divide, Matrix.of_apply, skew_entry (bonds_symm Λ) ih s t,
      ← neg_sub (energy Λ W ω s) (energy Λ W ω t), Complex.ofReal_neg, neg_div_neg_eq]

lemma residual_zero_diag (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (x : ℤ) (r : ℕ) (s : Config Λ) :
    ProductSystem.residual (bonds Λ) (correction Λ W ω x r) s s = 0 := by
  exact CharZero.eq_neg_self_iff.mp (skew_entry (bonds_symm Λ) (correction_symm Λ W ω x r) s s)

lemma residual_collar (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (x : ℤ) (r : ℕ) :
    Supported (collar x (r+1)) (ProductSystem.residual (bonds Λ) (correction Λ W ω x r)) := by
  induction r with
  | zero => exact first_supported Λ x
  | succ r ih =>
    apply residual_supported
    exact ProductSystem.OnSites.divide_local ih (Finset.Subset.refl _) (energy_influence Λ W ω _)

lemma correction_supported (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (x : ℤ)
    (hr : 1 ≤ r) : Supported (collar x r) (correction Λ W ω x r) := by
  cases r with
  | zero => omega
  | succ r =>
    exact ProductSystem.OnSites.divide_local (residual_collar Λ W ω x r) (Finset.Subset.refl _)
      (energy_influence Λ W ω _)

/-- The exact cancellation identities on all transitions through order m. -/
lemma valid (hg : Clean (collar x m) W δ ω) (hI : collar x m ⊆ Λ) (hd : 0 < δ) :
    ProductSystem.Recursion (realDiag (energy Λ W ω)) (bonds Λ) (correction Λ W ω x) m where
  start := sub_eq_zero.mpr (diag_commute _ _).eq
  step r hr :=
    ProductSystem.OnSites.divide_identity (residual_collar Λ W ω x r) hd
      ((hg.mono (collar_mono x hr)).gap ((collar_mono x hr).trans hI))
      (residual_zero_diag Λ W ω x r)

/-- Positive orders are controlled before summing over the order.
The price of the growing support has been included in the ratio a. -/
lemma correction_rows (hg : Clean (collar x m) W δ ω) (hI : collar x m ⊆ Λ)
    (hd : 0 < δ) (ha : 0 ≤ a) (hsmall : 2 * (2*m+1) ≤ a * δ) (hr : 1 ≤ r) (hrm : r ≤ m) :
    Rows (correction Λ W ω x r) (a^r) := by
  induction r, hr using Nat.le_induction with
  | base =>
    apply ProductSystem.OnSites.divide_rows (residual_collar Λ W ω x 0) (first_rows Λ x) hd
      ((hg.mono (collar_mono x hrm)).gap ((collar_mono x hrm).trans hI))
    rw [pow_one]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  | succ r hr ih =>
    have hs := residual_rows (correction_supported Λ W ω x hr) (ih (Nat.le_of_succ_le hrm))
      (pow_nonneg ha r)
    apply ProductSystem.OnSites.divide_rows (residual_collar Λ W ω x r) hs hd
      ((hg.mono (collar_mono x hrm)).gap ((collar_mono x hrm).trans hI))
    have hle : (r : ℝ) ≤ m := by exact_mod_cast Nat.le_of_succ_le hrm
    calc
      _ ≤ a * δ * a^r := mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg ha _)
      _ = _ := by rw [pow_succ]; ring

/-- The correction does not contain the extensive term of order zero. -/
def dressing (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (x : ℤ) (m : ℕ) : Op Λ :=
  ∑ r ∈ range m, correction Λ W ω x (r+1)

lemma dressing_supported (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (x : ℤ) (m : ℕ) :
    Supported (collar x m) (dressing Λ W ω x m) :=
  Supported.sum _ fun r hr =>
    (correction_supported Λ W ω x (Nat.succ_pos r)).mono (collar_mono x (mem_range.mp hr))

lemma dressing_selfAdjoint (Λ : Finset ℤ) (W : ℝ) (ω : ℤ → ℝ) (x : ℤ) (m : ℕ) :
    IsSelfAdjoint (dressing Λ W ω x m) :=
  selfAdjoint_finite_sum (fun r => (correction_hermitian Λ W ω x (r+1)).isSelfAdjoint) _

lemma dressing_norm (hg : Clean (collar x m) W δ ω) (hI : collar x m ⊆ Λ)
    (hd : 0 < δ) (ha : 0 ≤ a) (ha' : a < 1) (hsmall : 2 * (2*m+1) ≤ a * δ) :
    ‖dressing Λ W ω x m‖ ≤ a / (1 - a) := by
  calc
    _ ≤ ∑ r ∈ range m, ‖correction Λ W ω x (r+1)‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ range m, a^(r+1) := sum_le_sum fun r hr =>
      (correction_rows hg hI hd ha hsmall (Nat.succ_pos r) (mem_range.mp hr)).opNorm
        (by positivity) (correction_hermitian _ _ _ _ _)
    _ ≤ a / (1 - a) := by
      simp only [pow_succ, ← Finset.sum_mul]
      rw [le_div_iff₀ (sub_pos.mpr ha'), mul_right_comm, geom_sum_mul_neg]
      exact (mul_le_mul_of_nonneg_right (sub_le_self _ (pow_nonneg ha _))
        ha).trans_eq (one_mul _)

theorem dressed_commutator (hg : Clean (collar x m) W δ ω) (hI : collar x m ⊆ Λ)
    (hd : 0 < δ) (ha : 0 ≤ a) (hsmall : 2 * (2*m+1) ≤ a * δ) (hm : 1 ≤ m) :
    let Q := left Λ x + dressing Λ W ω x m
    ‖H Λ W ω * Q - Q * H Λ W ω‖ ≤ 2 * (2*m+1) * a^m := by
  have ht := (valid hg hI hd).telescope
  have hb := (correction_rows hg hI hd ha hsmall hm le_rfl).opNorm
    (pow_nonneg ha _) (correction_hermitian _ _ _ _ _)
  dsimp only at ht ⊢
  rw [sum_range_succ', correction_zero, add_comm _ (left Λ x)] at ht
  rw [H_split, dressing, ht, norm_neg]
  exact residual_norm (correction_supported Λ W ω x hm) hb

end Mbl.Heisenberg.Rotation

