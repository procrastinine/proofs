module

public import Mbl.Localization.Mixing
public import Mbl.Jacobi.Product

/-!
# Sharp spatial power of a hopping amplitude

A geometric change of basis bounds a cofactor by the full hopping
power for the distance between its two indices. At an eigenvalue that
cofactor is the corresponding entry of the eigenprojection times the
product of the level differences. A lower bound on the latter controls
both the old level gap and the decay of the old modes.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Matrix Finset

open Mbl.Jacobi

namespace Extension

variable {I : Type*} [Fintype I] [DecidableEq I] {A H : Matrix I I ℝ}
    {x : I → ℝ} {g M z δ : ℝ} {d : I → ℕ} {i : I}

/-- The adjugate transforms by similarity even when the matrix is singular. -/
theorem weighted_adjugate (A : Matrix I I ℝ) {w : I → ℝ} (hw : ∀ j, w j ≠ 0) :
    (weighted A w).adjugate = weighted A.adjugate w := by
  apply adjugate_similarity
  · rw [Matrix.diagonal_mul_diagonal]
    simp [mul_inv_cancel₀ (hw _)]
  · rw [Matrix.diagonal_mul_diagonal]
    simp [inv_mul_cancel₀ (hw _)]

/-- An off-diagonal cofactor costs at least one factor of the hopping
for every step from the first site to the second. -/
theorem cofactor_decay (h : Hopping A g) (hd : OneStep A d) (hg : 0 < g) (hg' : g ≤ 1)
    (hm : DiagonalBound A x M) (hz : |z| ≤ M + 1) (hi : d i = 0) (j : I) :
    |(Matrix.scalar I z - (A + diagonal x)).adjugate i j| ≤
      (2 * M + 2) ^ Fintype.card I * g ^ d j := by
  let r := Finset.univ.sup d
  have hw : window d r = Finset.univ := by
    refine Finset.eq_univ_iff_forall.mpr fun k => mem_window.mpr ?_
    exact Finset.le_sup (Finset.mem_univ _)
  have hA : activeRows (Matrix.scalar I z - A) (window d r) x =
      Matrix.scalar I z - (A + diagonal x) := by
    ext k l
    simp only [activeRows, Matrix.of_apply, hw, Finset.mem_univ, ite_true,
      Matrix.sub_apply, Matrix.add_apply, sub_sub]
  have hM := (abs_nonneg _).trans (hm i)
  have hc := cofactor_row_bound (by linarith : 1 ≤ 2 * M + 2)
    (system_rows h hd hg hg' hm hz r) i j
  rw [system, hA, weighted_adjugate _ (fun k => pow_ne_zero _ hg.ne'),
    weighted_apply, hi, pow_zero, one_mul, abs_div, abs_of_pos (pow_pos hg _),
    hw, Finset.card_univ, div_le_iff₀ (pow_pos hg _)] at hc
  exact hc

/-- A lower bound on the products of level differences. -/
def Regular (U : Modes H) (δ : ℝ) : Prop :=
  ∀ a, δ ≤ |∏ b ∈ Finset.univ.erase a, (U.energy a - U.energy b)|

theorem energy_bound (h : Hopping A g) (hg : g ≤ 1)
    (hm : DiagonalBound A x M) (U : Modes (A + diagonal x)) (a : I) :
    |U.energy a| ≤ M + 1 := by
  have hn : ∃ i, U.entry a i ≠ 0 := by
    by_contra! hz
    have he := U.row_sum a
    simp [hz] at he
  obtain ⟨i, hi⟩ := hn
  exact h.energy_bound hg hm (U.eigen a) hi

theorem regular_of_product (ha : A.IsHermitian) (h : Hopping A g) (hg : g ≤ 1)
    (hm : DiagonalBound A x M) (hp : ¬ SmallProduct ha (M + 1) δ x) :
    Regular (modeBasis ha x) δ := by
  intro a
  exact (lt_of_not_ge fun he => hp ⟨a, abs_le.mp
    (energy_bound h hg hm (modeBasis ha x) a), he⟩).le

/-- Common loss factor from the spectral product. -/
def loss (n : ℕ) (M δ : ℝ) := (2 * M + 2) ^ n / δ

theorem loss_pos (n : ℕ) (hM : 0 ≤ M) (hδ : 0 < δ) : 0 < loss n M δ := by
  unfold loss
  positivity

theorem Regular.separated {U : Modes H} (hr : Regular U δ) (hM : 0 ≤ M)
    (he : ∀ a, |U.energy a| ≤ M + 1) :
    Separated U (loss (Fintype.card I) M δ)⁻¹ := by
  intro a c hac
  let S := (Finset.univ.erase a).erase c
  have hb (b : I) : |U.energy a - U.energy b| ≤ 2 * M + 2 := by
    linarith [abs_sub (U.energy a) (U.energy b), he a, he b]
  have hc : c ∈ Finset.univ.erase a :=
    Finset.mem_erase.mpr ⟨hac.symm, Finset.mem_univ _⟩
  have hprod : ∏ b ∈ S, |U.energy a - U.energy b| ≤ (2 * M + 2) ^ Fintype.card I := by
    refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun b _ => hb b)).trans ?_
    rw [Finset.prod_const]
    exact pow_le_pow_right₀ (by linarith) (Finset.card_le_univ S)
  rw [loss, inv_div, div_le_iff₀ (by positivity)]
  have ht := hr a
  rw [abs_prod, ← Finset.mul_prod_erase _ _ hc] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left hprod (abs_nonneg _))

theorem Regular.entry {ha : A.IsHermitian} (hr : Regular (modeBasis ha x) δ)
    (hδ : 0 < δ) (h : Hopping A g) (hd : OneStep A d) (hg : 0 < g) (hg' : g ≤ 1)
    (hm : DiagonalBound A x M) (hi : d i = 0) (j a : I) :
    |(modeBasis ha x).entry a i| * |(modeBasis ha x).entry a j| ≤
      loss (Fintype.card I) M δ * g ^ d j := by
  have hc := cofactor_decay h hd hg hg' hm
    (energy_bound h hg' hm (modeBasis ha x) a) hi j
  change |(Matrix.scalar I ((ha.add (isHermitian_diagonal x)).eigenvalues a) -
    (A + diagonal x)).adjugate i j| ≤ _ at hc
  rw [cofactor_eigenvalue_pair, abs_mul, abs_mul] at hc
  rw [loss, div_mul_eq_mul_div, le_div_iff₀ hδ]
  exact (mul_le_mul_of_nonneg_left (hr a) (by positivity)).trans hc

theorem Regular.overlap {ha : A.IsHermitian} (hr : Regular (modeBasis ha x) δ)
    (hδ : 0 < δ) (h : Hopping A g) (hd : OneStep A d) (hg : 0 < g) (hg' : g ≤ 1)
    (hm : DiagonalBound A x M) (hi : d i = 0) (j : I) :
    (modeBasis ha x).overlap i j ≤
      Fintype.card I * (loss (Fintype.card I) M δ * g ^ d j) := by
  exact (Finset.sum_le_sum fun a _ => hr.entry hδ h hd hg hg' hm hi j a).trans_eq (by simp)

end Extension

end Mbl.Localization
