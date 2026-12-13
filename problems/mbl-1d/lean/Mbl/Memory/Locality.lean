module

public import Mbl.Memory.Ising
public import Mbl.Memory.Region

/-!
# Locality of the inverse commutator

A transition is local if the two configurations differ only in a prescribed
set. If a matrix also commutes with the active flips outside that set, its
commutator with the transverse field depends only on the terms within the
set. Inverting the commutator with a diagonal energy preserves the set of
transitions and requires inspecting the energy differences in a larger region.

-/

@[expose] public section

noncomputable section

namespace Mbl.Memory

open Matrix
open scoped Matrix.Norms.L2Operator

namespace Ising

variable {I : Type*}

variable [DecidableEq I]

/-- Only active transverse fields matter for propagation. Inactive spins may
appear as classical parameters in any of the energy differences. -/
def Spread (D : Bits I → ℝ) (V : I → ℝ) (S T : Finset I) : Prop :=
  ∀ i, V i ≠ 0 → i ∉ T → ∀ x y, Outside S x y →
    D (flip i x) - D (flip i y) = D x - D y

/-- A local observable, possibly depending diagonally on frozen spins. -/
structure Local (V : I → ℝ) (S : Finset I) (A : Matrix (Bits I) (Bits I) ℂ) : Prop where
  support : ∀ x y, A x y ≠ 0 → Outside S x y
  fixed : ∀ i, V i ≠ 0 → i ∉ S → ∀ x y, A (flip i x) (flip i y) = A x y

variable {V : I → ℝ} {D : Bits I → ℝ} {S T : Finset I}
    {A : Matrix (Bits I) (Bits I) ℂ}

theorem Local.mono (h : Local V S A) (hST : S ⊆ T) : Local V T A where
  support := fun x y ha => (h.support x y ha).mono hST
  fixed := fun i hv hi => h.fixed i hv (mt (@hST i) hi)

theorem Outside.flip_left {x y : Bits I} {i : I} (h : Outside S (flip i x) y)
    (hi : i ∈ S) : Outside S x y := fun j hj => by
  simpa only [flip_other (show j ≠ i from fun e => hj (e.symm ▸ hi))] using h j hj

theorem Outside.flip_right {x y : Bits I} {i : I} (h : Outside S x (flip i y))
    (hi : i ∈ S) : Outside S x y := fun j hj => by
  simpa only [flip_other (show j ≠ i from fun e => hj (e.symm ▸ hi))] using h j hj

variable [Fintype I]

theorem siteZ_local {j : I} (hj : j ∈ S) (V : I → ℝ) : Local V S (siteZ j) where
  support x y h := by
    by_cases hxy : x = y
    · subst y
      exact fun _ _ => rfl
    · exact (h (Matrix.diagonal_apply_ne _ hxy)).elim
  fixed i _ hi x y := by
    have hji : j ≠ i := fun e => hi (e ▸ hj)
    simp [siteZ, realDiag, Matrix.diagonal_apply, spin, flip_other hji,
      (show flip i x = flip i y ↔ x = y from (flipEquiv i).injective.eq_iff)]

/-- Negative of the commutator with the transverse field. -/
def drive (V : I → ℝ) (A : Matrix (Bits I) (Bits I) ℂ) : Matrix (Bits I) (Bits I) ℂ :=
  A * field V - field V * A

theorem drive_apply (V : I → ℝ) (A : Matrix (Bits I) (Bits I) ℂ) (x y : Bits I) :
    drive V A x y = ∑ i, (V i : ℂ) * (A x (flip i y) - A (flip i x) y) := by
  simp only [drive, field, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.sub_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, siteX_mul, mul_siteX, mul_sub, Finset.sum_sub_distrib]

/-- Flips outside the support cancel exactly, before applying a norm bound. -/
theorem Local.drive_apply (h : Local V S A) (x y : Bits I) :
    drive V A x y = ∑ i ∈ S, (V i : ℂ) * (A x (flip i y) - A (flip i x) y) := by
  rw [Ising.drive_apply]
  refine (Finset.sum_subset (Finset.subset_univ S) fun i _ hi => ?_).symm
  by_cases hv : V i = 0
  · simp [hv]
  · have e := h.fixed i hv hi x (flip i y)
    rw [flip_flip] at e
    rw [e, sub_self, mul_zero]

theorem Local.drive_local (h : Local V S A) : Local V S (drive V A) where
  support x y hxy := by
    by_contra he
    apply hxy
    rw [h.drive_apply]
    refine Finset.sum_eq_zero fun i hi => ?_
    have h1 : A x (flip i y) = 0 := by
      by_contra hne
      exact he ((h.support _ _ hne).flip_right hi)
    have h2 : A (flip i x) y = 0 := by
      by_contra hne
      exact he ((h.support _ _ hne).flip_left hi)
    rw [h1, h2, sub_zero, mul_zero]
  fixed i hv hi x y := by
    rw [h.drive_apply, h.drive_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [flip_comm j i y, flip_comm j i x, h.fixed i hv hi, h.fixed i hv hi]

/-- Divide the residual by a classical energy difference. The convention
for zero denominator makes the construction total. Only nonzero residuals
will need a lower bound on the denominator. -/
def correction (D : Bits I → ℝ) (V : I → ℝ) (A : Matrix (Bits I) (Bits I) ℂ) :
    Matrix (Bits I) (Bits I) ℂ :=
  Matrix.of fun x y => drive V A x y / ((D x - D y : ℝ) : ℂ)

theorem Local.correction_local (h : Local V S A) (hST : S ⊆ T) (hp : Spread D V S T) :
    Local V T (correction D V A) where
  support x y hxy := by
    apply Outside.mono _ hST
    apply h.drive_local.support
    intro he
    exact hxy (by simp [correction, he])
  fixed i hv hi x y := by
    simp only [correction, Matrix.of_apply, h.drive_local.fixed i hv (mt (@hST i) hi)]
    by_cases he : drive V A x y = 0
    · simp [he]
    · rw [hp i hv hi x y (h.drive_local.support x y he)]

theorem drive_transpose (V : I → ℝ) (hA : A.IsSymm) :
    (drive V A)ᵀ = -drive V A := by
  rw [drive, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
    hA.eq, (field_symm V).eq, neg_sub]

theorem drive_star (V : I → ℝ) (hA : A.IsHermitian) :
    star (drive V A) = -drive V A := by
  rw [drive, star_sub, star_mul, star_mul, hA.isSelfAdjoint.star_eq,
    (field_hermitian V).isSelfAdjoint.star_eq, neg_sub]

/-- Real symmetry removes the diagonal obstruction at every step. -/
theorem drive_diag (V : I → ℝ) (hA : A.IsSymm) (x : Bits I) : drive V A x x = 0 := by
  rw [drive_apply]
  exact Finset.sum_eq_zero fun i _ => by rw [hA.apply x (flip i x), sub_self, mul_zero]

theorem correction_symm (D : Bits I → ℝ) (V : I → ℝ) (hA : A.IsSymm) :
    (correction D V A).IsSymm := by
  refine Matrix.IsSymm.ext fun x y => ?_
  have h : drive V A y x = -drive V A x y :=
    congrArg (fun B : Matrix (Bits I) (Bits I) ℂ => B x y) (drive_transpose V hA)
  simp only [correction, Matrix.of_apply, h, ← neg_sub (D x) (D y),
    Complex.ofReal_neg, neg_div_neg_eq]

theorem correction_hermitian (D : Bits I → ℝ) (V : I → ℝ) (hA : A.IsHermitian) :
    (correction D V A).IsHermitian := by
  refine Matrix.IsHermitian.ext fun x y => ?_
  have h : star (drive V A y x) = -drive V A x y :=
    congrArg (fun B : Matrix (Bits I) (Bits I) ℂ => B x y) (drive_star V hA)
  simp [correction, star_div₀, h]
  rw [← neg_sub (D x : ℂ) (D y : ℂ), neg_div_neg_eq]

/-- One local division cancels the full preceding commutator. -/
theorem correction_identity {δ : ℝ} (hδ : 0 < δ) (hg : Gap D S δ)
    (h : Local V S A) (hA : A.IsSymm) :
    realDiag D * correction D V A - correction D V A * realDiag D = drive V A := by
  ext x y
  rw [Matrix.sub_apply, realDiag, Matrix.diagonal_mul, Matrix.mul_diagonal,
    mul_comm _ (D y : ℂ), ← sub_mul, ← Complex.ofReal_sub]
  simp only [correction, Matrix.of_apply]
  by_cases he : drive V A x y = 0
  · simp [he]
  · have hne : x ≠ y := by rintro rfl; exact he (drive_diag V hA x)
    have hn : D x - D y ≠ 0 := abs_pos.mp (hδ.trans_le (hg x y hne (h.drive_local.support x y he)))
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hn)

/-- Growth of absolute row sums depends on the field inside the preceding
support. It has no factor from inactive or exterior spins. -/
theorem Local.drive_rows {r M : ℝ} (h : Local V S A) (hr : 0 ≤ r) (hA : Rows A r)
    (hm : ∑ i ∈ S, |V i| ≤ M) : Rows (drive V A) (2 * M * r) := by
  intro x
  calc
    _ ≤ ∑ y, ∑ i ∈ S, |V i| * (‖A x (flip i y)‖ + ‖A (flip i x) y‖) := by
      refine Finset.sum_le_sum fun y _ => ?_
      rw [h.drive_apply]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (abs_nonneg _)
    _ ≤ ∑ i ∈ S, |V i| * (r + r) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib,
        show ∑ y, ‖A x (flip i y)‖ = ∑ y, ‖A x y‖ from
          Equiv.sum_comp (flipEquiv i) (fun y => ‖A x y‖)]
      exact mul_le_mul_of_nonneg_left (add_le_add (hA x) (hA (flip i x))) (abs_nonneg _)
    _ ≤ 2 * M * r := by
      rw [← Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ r + r)).trans_eq (by ring)

/-- The norm of the remaining commutator follows from the same estimate,
since multiplying a skew-Hermitian matrix by `i` makes it Hermitian. -/
theorem Local.drive_opNorm {r M : ℝ} (h : Local V S A) (hr : 0 ≤ r) (hA : Rows A r)
    (hm : ∑ i ∈ S, |V i| ≤ M) (hherm : A.IsHermitian) : ‖drive V A‖ ≤ 2 * M * r := by
  have hm0 : 0 ≤ M := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hm
  have hi : (Complex.I • drive V A).IsHermitian := by
    change star (Complex.I • drive V A) = _
    rw [star_smul, drive_star V hherm, Complex.star_def, Complex.conj_I, neg_smul_neg]
  have hrow : Rows (Complex.I • drive V A) (2 * M * r) := by
    intro x
    simpa only [Matrix.smul_apply, norm_smul, Complex.norm_I, one_mul] using
      h.drive_rows hr hA hm x
  simpa only [norm_smul, Complex.norm_I, one_mul] using hrow.opNorm (by positivity) hi

/-- Divide by a local gap, paying one factor of the inverse gap in the row bound. -/
theorem Local.correction_rows {δ a r M : ℝ} (h : Local V S A) (hr : 0 ≤ r) (hA : Rows A r)
    (hm : ∑ i ∈ S, |V i| ≤ M) (hδ : 0 < δ) (hg : Gap D S δ) (ha : 2 * M ≤ a * δ) :
    Rows (correction D V A) (a * r) := by
  intro x
  apply le_of_mul_le_mul_right _ hδ
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ y, ‖drive V A x y‖ := by
      refine Finset.sum_le_sum fun y _ => ?_
      simp only [correction, Matrix.of_apply, norm_div, Complex.norm_real, Real.norm_eq_abs]
      by_cases he : drive V A x y = 0
      · simp [he]
      · by_cases hxy : x = y
        · simp [hxy]
        · have hd := hg x y hxy (h.drive_local.support x y he)
          rw [div_mul_eq_mul_div, div_le_iff₀ (hδ.trans_le hd)]
          exact mul_le_mul_of_nonneg_left hd (norm_nonneg _)
    _ ≤ 2 * M * r := h.drive_rows hr hA hm x
    _ ≤ a * r * δ := (mul_le_mul_of_nonneg_right ha hr).trans_eq (by ring)

end Ising
end Mbl.Memory
