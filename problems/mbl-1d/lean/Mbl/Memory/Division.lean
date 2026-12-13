module

public import Mbl.Memory.Support
public import Mbl.Memory.Cancellation
public import Mbl.Memory.RowNorm

/-!
# Inverting a classical commutator on one region

For a local residual, division uses only energy differences on its
transition set. A surrounding region suffices for the support of the
answer. The trace identity applies sector by sector, with each sector
specified by a fixed exterior configuration.

-/

@[expose] public section

noncomputable section

namespace Mbl.Memory

open Matrix
open scoped Matrix.Norms.L2Operator

open Ising

namespace ProductSystem

variable {I : Type*} {σ : I → Type*} {S T : Finset I}
    {D : Config σ → ℝ} {V A B : Op σ} {δ : ℝ}

/-- Entrywise inverse of commutation with a diagonal matrix, using zero
for every zero denominator. -/
def divide (D : Config σ → ℝ) (A : Op σ) : Op σ :=
  Matrix.of fun x y => A x y / ((D x - D y : ℝ) : ℂ)

theorem divide_hermitian (D : Config σ → ℝ) (h : star A = -A) :
    (divide D A).IsHermitian := by
  refine Matrix.IsHermitian.ext fun x y => ?_
  have he : star (A y x) = -A x y := congrArg (fun B : Op σ => B x y) h
  simp [divide, star_div₀, he]
  rw [← neg_sub (D x : ℂ) (D y : ℂ), neg_div_neg_eq]

theorem OnSites.divide_local (ha : OnSites S A) (hst : S ⊆ T) (hd : Influence D S T) :
    OnSites T (divide D A) where
  support x y he := by
    have hn : A x y ≠ 0 := fun h => he (by simp [divide, h])
    exact (ha.support x y hn).mono hst
  fixed g hg x y := by
    simp only [divide, Matrix.of_apply, ha.fixed g (fun i hi => hg i (hst hi))]
    by_cases he : A x y = 0
    · simp [he]
    · have hxy := ha.support x y he
      have hgxy : Outside S (relabel g x) (relabel g y) := by
        intro i hi
        simp only [relabel, hxy i hi]
      rw [hd _ _ hgxy _ _ hxy (fun i hi => hg i hi _) (fun i hi => hg i hi _)]

variable [DecidableEq I] [Fintype I] [∀ i, Fintype (σ i)]

theorem residual_skew (hv : V.IsHermitian) (ha : A.IsHermitian) :
    star (residual V A) = -residual V A := by
  rw [residual, star_sub, star_mul, star_mul, hv.isSelfAdjoint.star_eq,
    ha.isSelfAdjoint.star_eq, neg_sub]

theorem rows_residual {M r : ℝ} (hv : Rows V M) (ha : Rows A r) (hm : 0 ≤ M) (hr : 0 ≤ r) :
    Rows (residual V A) (2 * M * r) :=
  ((ha.mul hv hm).sub (hv.mul ha hr)).mono (by linarith)

theorem OnSites.divide_rows {r s : ℝ} (ha : OnSites S A) (hr : Rows A r)
    (hδ : 0 < δ) (hg : Gap D S δ) (hs : r ≤ s * δ) : Rows (divide D A) s := by
  intro x
  apply le_of_mul_le_mul_right _ hδ
  rw [Finset.sum_mul]
  refine (Finset.sum_le_sum (g := fun y => ‖A x y‖) ?_).trans ((hr x).trans hs)
  intro y _
  simp only [divide, Matrix.of_apply, norm_div, Complex.norm_real, Real.norm_eq_abs]
  by_cases he : A x y = 0
  · simp [he]
  by_cases hxy : x = y
  · simp [hxy]
  have hd := hg x y hxy (ha.support x y he)
  rw [div_mul_eq_mul_div, div_le_iff₀ (hδ.trans_le hd)]
  exact mul_le_mul_of_nonneg_left hd (norm_nonneg _)

variable [∀ i, DecidableEq (σ i)]

theorem OnSites.divide_identity (ha : OnSites S A) (hδ : 0 < δ) (hg : Gap D S δ)
    (hz : ∀ x, A x x = 0) :
    realDiag D * divide D A - divide D A * realDiag D = A := by
  ext x y
  rw [Matrix.sub_apply, realDiag, Matrix.diagonal_mul, Matrix.mul_diagonal,
    mul_comm _ (D y : ℂ), ← sub_mul, ← Complex.ofReal_sub, divide, Matrix.of_apply]
  by_cases he : A x y = 0
  · simp [he]
  · have hne : x ≠ y := by rintro rfl; exact he (hz x)
    have hn : D x - D y ≠ 0 := abs_pos.mp (hδ.trans_le (hg x y hne (ha.support x y he)))
    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hn)

/-- Diagonal indicator of a fixed exterior configuration. -/
def sector (S : Finset I) (x : Config σ) : Config σ → ℂ := by
  classical
  exact fun y => if Outside S x y then 1 else 0

theorem OnSites.sector_commute (hv : OnSites S V) (x : Config σ) :
    Commute (diagonal (sector S x)) V := by
  apply Matrix.ext
  intro y z
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases he : V y z = 0
  · rw [he, mul_zero, zero_mul]
  · have hyz := hv.support y z he
    have ho : Outside S x y ↔ Outside S x z :=
      ⟨fun h => h.trans hyz, fun h => h.trans hyz.symm⟩
    by_cases h : Outside S x y
    · simp [sector, h, ho.mp h]
    · simp [sector, h, mt ho.mpr h]

/-- The local gap alone resolves the diagonal obstruction. Other
exterior configurations may have overlapping or identical spectra. -/
theorem Recursion.local_diag {P : ℕ → Op σ} {r : ℕ}
    (hp : Recursion (realDiag D) V P r)
    (hv : OnSites S V) (hδ : 0 < δ) (hg : Gap D S δ) (x : Config σ) :
    residual V (P r) x x = 0 := by
  refine hp.residual_diag x (hv.sector_commute x) ?_ ?_
  · have hrefl : Outside S x x := fun _ _ => rfl
    simp [sector, hrefl]
  · intro y hy hn
    have hxy : Outside S x y := by
      by_contra he
      simp [sector, he] at hy
    exact sub_ne_zero.mp (abs_pos.mp (hδ.trans_le (hg x y hn hxy)))

end ProductSystem
end Mbl.Memory
