module

public import Mbl.Localization.Cramer

/-!
# Deterministic attenuation through a finite window

Let the total off-diagonal strength in each row be at most `g ≤ 1`.
Conjugating the eigenvector equation by the weight `g^distance` keeps
the row sums bounded while multiplying the boundary data by `g^(r+1)`.
Cramer's rule now controls each central amplitude times the principal
determinant. The statement has no restriction on ambient volume.

-/

@[expose] public section

noncomputable section

namespace Mbl.Localization

open Finset Matrix MeasureTheory
open scoped ENNReal

open Mbl.Jacobi

variable {I : Type*} [DecidableEq I] [Fintype I] {A : Matrix I I ℝ}
    {x v : I → ℝ} {g M z : ℝ} {d : I → ℕ} {r : ℕ}

/-- Total strength of all hops in each row. -/
def Hopping (A : Matrix I I ℝ) (g : ℝ) : Prop :=
  ∀ i, ∑ j ∈ Finset.univ.erase i, |A i j| ≤ g

/-- Bound on the actual diagonal, including the disorder. -/
def DiagonalBound (A : Matrix I I ℝ) (x : I → ℝ) (M : ℝ) : Prop :=
  ∀ i, |A i i + x i| ≤ M

/-- Distances from the chosen center can increase by at most one per hop. -/
def OneStep (A : Matrix I I ℝ) (d : I → ℕ) : Prop :=
  ∀ i j, A i j ≠ 0 → d j ≤ d i + 1

/-- The inspected region and the first exterior shell. -/
def window (d : I → ℕ) (r : ℕ) : Finset I := Finset.univ.filter (fun j => d j ≤ r)

def shell (d : I → ℕ) (r : ℕ) : Finset I := Finset.univ.filter (fun j => d j = r + 1)

omit [DecidableEq I] in
@[simp] theorem mem_window {i : I} : i ∈ window d r ↔ d i ≤ r := by simp [window]

omit [DecidableEq I] in
@[simp] theorem mem_shell {i : I} : i ∈ shell d r ↔ d i = r + 1 := by simp [shell]

/-- An elementary Gershgorin estimate, using an arbitrary nonzero
coordinate only to certify that the vector is nonzero. -/
theorem Hopping.energy_bound (h : Hopping A g) (hg : g ≤ 1) (hm : DiagonalBound A x M)
    (hv : (A + diagonal x) *ᵥ v = z • v) {c : I} (hc : v c ≠ 0) : |z| ≤ M + 1 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun k => |v k|)
    ⟨c, Finset.mem_univ _⟩
  have hp := (abs_pos.mpr hc).trans_le (hi c (mem_univ _))
  have hrow : ∑ j, |(A + diagonal x) i j| ≤ M + 1 := by
    rw [← Finset.add_sum_erase _ _ (mem_univ i)]
    refine add_le_add ?_ (le_trans ?_ ((h i).trans hg))
    · simpa only [Matrix.add_apply, Matrix.diagonal_apply_eq] using hm i
    · refine Finset.sum_le_sum fun j hj => ?_
      rw [Matrix.add_apply, Matrix.diagonal_apply_ne _ (mem_erase.mp hj).1.symm, add_zero]
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = |((A + diagonal x) *ᵥ v) i| := by rw [hv, Pi.smul_apply, smul_eq_mul, abs_mul]
    _ ≤ ∑ j, |(A + diagonal x) i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |(A + diagonal x) i j| * |v i| := Finset.sum_le_sum fun j hj => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hi j hj) (abs_nonneg _)
    _ ≤ (M + 1) * |v i| := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hrow hp.le

/-- Weighted finite-volume matrix at a fixed energy. -/
def system (A : Matrix I I ℝ) (x : I → ℝ) (d : I → ℕ) (r : ℕ) (z g : ℝ) :=
  weighted (activeRows (Matrix.scalar I z - A) (window d r) x) (fun i => g ^ d i)

theorem system_diag (hg : 0 < g) {i : I} (hi : d i ≤ r) :
    system A x d r z g i i = z - (A i i + x i) := by
  rw [system, weighted_apply, mul_div_cancel_left₀ _ (by positivity)]
  simp [activeRows, hi, Matrix.scalar_apply, sub_add_eq_sub_sub]

theorem system_offdiag (hd : OneStep A d) (hg : 0 < g) (hg' : g ≤ 1)
    {i j : I} (hi : d i ≤ r) (hne : i ≠ j) :
    |system A x d r z g i j| ≤ |A i j| / g := by
  rw [system, weighted_apply]
  simp only [activeRows, Matrix.of_apply, mem_window, hi, ite_true, Matrix.sub_apply,
    Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hne, zero_sub, sub_zero, abs_div,
    abs_mul, abs_neg, abs_of_pos (pow_pos hg _)]
  by_cases he : A i j = 0
  · simp [he]
  · have hp := pow_le_pow_of_le_one hg.le hg' (hd i j he)
    rw [div_le_div_iff₀ (by positivity) hg, mul_comm _ |A i j|, mul_assoc, ← pow_succ]
    exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)

theorem system_rows (h : Hopping A g) (hd : OneStep A d) (hg : 0 < g) (hg' : g ≤ 1)
    (hm : DiagonalBound A x M) (hz : |z| ≤ M + 1) (r : ℕ) (i : I) :
    ∑ j, |system A x d r z g i j| ≤ if i ∈ window d r then 2 * M + 2 else 1 := by
  by_cases hi : d i ≤ r
  · rw [ite_eq_left (mem_window.mpr hi), ← Finset.add_sum_erase _ _ (mem_univ i), system_diag hg hi]
    have he : ∑ j ∈ Finset.univ.erase i, |system A x d r z g i j| ≤ 1 := by
      refine (Finset.sum_le_sum fun j hj =>
        system_offdiag hd hg hg' hi (mem_erase.mp hj).1.symm).trans ?_
      rw [← Finset.sum_div, div_le_iff₀ hg, one_mul]
      exact h _
    linarith [abs_sub z (A i i + x i), hm i]
  · rw [ite_eq_right (mt mem_window.mp hi)]
    have he (j : I) : system A x d r z g i j = if j = i then 1 else 0 := by
      rw [system, weighted_apply]
      by_cases hji : j = i
      · subst j
        simp [activeRows, hi, pow_ne_zero _ hg.ne']
      · simp [activeRows, hi, hji, Pi.single_apply]
    simp [he, apply_ite abs]

/-- Keep one shell of exterior data when restricting an eigenvector. -/
def cutVec (v : I → ℝ) (d : I → ℕ) (r : ℕ) (i : I) :=
  if d i ≤ r + 1 then v i else 0

theorem active_source (hd : OneStep A d) (hv : (A + diagonal x) *ᵥ v = z • v)
    (r : ℕ) (i : I) :
    (activeRows (Matrix.scalar I z - A) (window d r) x *ᵥ cutVec v d r) i =
      if d i = r + 1 then v i else 0 := by
  by_cases hi : d i ≤ r
  · rw [ite_eq_right (by omega : d i ≠ r + 1)]
    have he : ((Matrix.scalar I z - (A + diagonal x)) *ᵥ v) i = 0 := by
      rw [Matrix.sub_mulVec, hv, Matrix.scalar_apply, Pi.sub_apply,
        Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, sub_self]
    refine Eq.trans ?_ he
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [activeRows, Matrix.of_apply, mem_window, hi, ite_true, sub_sub, cutVec]
    by_cases hj : d j ≤ r + 1
    · rw [ite_eq_left hj]
    · have hne : i ≠ j := fun h => hj (by rw [← h]; omega)
      have ha : A i j = 0 := by
        by_contra h
        exact hj ((hd i j h).trans (Nat.succ_le_succ hi))
      simp [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hne, ha]
  · simp only [Matrix.mulVec, dotProduct, activeRows, Matrix.of_apply, mem_window, hi, ite_false]
    rw [Finset.sum_eq_single i]
    · simp only [Pi.single_eq_same, one_mul, cutVec]
      simp only [show d i ≤ r + 1 ↔ d i = r + 1 by omega]
    · intro j _ hj
      simp [hj]
    · simp

/-- A determinant controls the central amplitude by an exponentially
weighted sum on the *first shell only*. The inequality is valid at every
energy, and a zero hopping never requires division. -/
theorem window_transfer (h : Hopping A g) (hd : OneStep A d) (hg : 0 < g) (hg' : g ≤ 1)
    (hm : DiagonalBound A x M) (hv : (A + diagonal x) *ᵥ v = z • v)
    {i : I} (hi : d i = 0) (r : ℕ) :
    |principal A (window d r) x z| * |v i| ≤
      (2 * M + 2) ^ (window d r).card * g ^ (r + 1) * ∑ j ∈ shell d r, |v j| := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hm i)
  by_cases he : v i = 0
  · rw [he, abs_zero, mul_zero]
    positivity
  have hz := h.energy_bound hg' hm hv he
  let w : I → ℝ := fun j => g ^ d j
  have hw (j : I) : w j ≠ 0 := pow_ne_zero _ hg.ne'
  let u := cutVec v d r
  have hi' : w i * u i = v i := by simp [w, u, hi, cutVec]
  have heq (j : I) :
      |(system A x d r z g *ᵥ fun k => w k * u k) j| =
      if d j = r + 1 then g ^ (r + 1) * |v j| else 0 := by
    rw [system, weighted_mulVec _ hw]
    unfold u
    rw [active_source hd hv]
    by_cases hj : d j = r + 1
    · simp [w, hj, abs_mul, abs_of_pos (pow_pos hg _)]
    · simp [hj]
  have hc := cramer_bound (by linarith : 1 ≤ 2 * M + 2)
    (system_rows h hd hg hg' hm hz r) (fun k => w k * u k) i
  have hdet : (system A x d r z g).det = principal A (window d r) x z := weighted_det _ hw
  rw [hdet, hi'] at hc
  simp_rw [heq] at hc
  rw [← Finset.sum_filter, ← Finset.mul_sum, ← mul_assoc] at hc
  exact hc

end Mbl.Localization
