module

public import Mbl.Jacobi.Principal

/-!
# Localization of a boundary forcing term

At an arbitrary energy a gap between two spectra separates that energy
from at least one of the spectra. For the corresponding restriction
the missing bond is the only forcing term in the eigenvalue equation.
-/

@[expose] public section
noncomputable section

open Matrix Finset

namespace Mbl.Jacobi

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {A : Matrix I I ℝ} {B : Matrix J J ℝ} {U : Localization.Modes A} {V : Localization.Modes B}
    {H E b : ℝ}

lemma CrossGap.one_side (h : CrossGap U V H) (hH : 0 ≤ H) (E : ℝ) :
    (∀ i, 1 ≤ (2*H) * |U.energy i - E|) ∨ (∀ j, 1 ≤ (2*H) * |V.energy j - E|) := by
  by_contra! hh
  obtain ⟨⟨i,hi⟩,j,hj⟩ := hh
  have ht := abs_sub_le (U.energy i) E (V.energy j)
  rw [abs_sub_comm E] at ht
  linarith [mul_le_mul_of_nonneg_left ht hH, h i j]

namespace Sylvester

private def point (E : ℝ) : Localization.Modes (Matrix.of fun _ _ : Unit => E) where
  energy := fun _ => E
  entry := fun _ _ => 1
  eigen _ := by ext; simp [mulVec, dotProduct]
  orthogonal _ _ := by simp
  complete _ _ := by simp

lemma column_bound (h : ∀ i, 1 ≤ H * |U.energy i - E|) (v : I → ℝ) :
    ∑ i, v i ^ 2 ≤ H ^ 2 * ∑ i, ((A *ᵥ v) i - E * v i) ^ 2 := by
  have hg : CrossGap U (point E) H := fun i _ => h i
  have hh := bound hg (Matrix.of fun i (_ : Unit) => v i)
  simpa [Matrix.mul_apply, mulVec, dotProduct, mul_comm E] using hh

/-- An entrywise resolvent estimate with no volume loss when the
residual is supported on at most one site. -/
lemma boundary (h : ∀ i, 1 ≤ H * |U.energy i - E|) (hH : 0 ≤ H) (hb : 0 ≤ b)
    (v : I → ℝ) (hr : ∀ i, |(A *ᵥ v) i - E * v i| ≤ b)
    (hs : ∀ i j, (A *ᵥ v) i - E * v i ≠ 0 → (A *ᵥ v) j - E * v j ≠ 0 → i = j)
    (i : I) : |v i| ≤ H * b := by
  let f := fun j => (A *ᵥ v) j - E * v j
  have hf : ∑ j, f j ^ 2 ≤ b ^ 2 := by
    by_cases hx : ∃ j, f j ≠ 0
    · obtain ⟨j,hj⟩ := hx
      rw [sum_eq_single_of_mem j (mem_univ _)]
      · rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hr j) _
      · intro l _ hl
        have h0 : f l = 0 := by_contra fun h0 => hl (hs l j h0 hj)
        rw [h0, zero_pow (by decide : 2 ≠ 0)]
    · push Not at hx
      simp [hx, sq_nonneg]
  have hi : v i ^ 2 ≤ ∑ j, v j ^ 2 :=
    single_le_sum (f := fun j => v j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
  have hh := (hi.trans (column_bound h v)).trans (mul_le_mul_of_nonneg_left hf (sq_nonneg H))
  rw [← mul_pow] at hh
  exact abs_le.mpr (abs_le_of_sq_le_sq' hh (mul_nonneg hH hb))

end Sylvester

variable {n k l : ℕ} {D : Chain n} {s : Finset (Fin n)} {M : ℝ}

lemma Chain.window_bound_at (h : ∀ i, 1 ≤ H * |(D.windowModes s).energy i - E|)
    (hH : 0 ≤ H) {z : ℝ} (f : ℕ → ℝ)
    (hf : ∀ i : Fin n, i ∉ s → f (site i) = 0)
    (hr : ∀ i ∈ s, D.action f (site i) - E * f (site i) = if site i = k then z else 0)
    (i : Fin n) (hi : i ∈ s) : |f (site i)| ≤ H * |z| := by
  let v := fun i : s => f (site i.val)
  have hc (j : s) :
      (D.window s *ᵥ v) j - E * v j = if site j.val = k then z else 0 := by
    rw [D.window_action f hf j]
    exact hr _ j.property
  refine Sylvester.boundary h hH (abs_nonneg z) v ?_ ?_ ⟨i,hi⟩
  · intro j
    rw [hc]
    split
    · exact le_refl _
    · rw [abs_zero]; exact abs_nonneg _
  · intro j l hj hl
    rw [hc] at hj hl
    apply Subtype.ext
    apply site_injective
    exact (of_not_not fun hn => hj (ite_eq_right hn)).trans
      (of_not_not fun hn => hl (ite_eq_right hn)).symm

namespace Modes

variable (S : Modes D) (a : Fin n)

lemma above_bound (hM : Bounded D M)
    (h : ∀ i, 1 ≤ H * |(D.windowModes (above n k)).energy i - S.e a|)
    (hH : 0 ≤ H) (hk : k < l) (hl : l ≤ n) :
    |S.u a l| ≤ H * (M * |S.u a k|) := by
  let f := fun j => if k < j then S.u a j else 0
  have hs (i : Fin n) (hi : i ∉ above n k) : f (site i) = 0 :=
    ite_eq_right (mt mem_above.mpr hi)
  have hr (i : Fin n) (hi : i ∈ above n k) :
      D.action f (site i) - S.e a * f (site i) =
        if site i = k+1 then -(D.t k * S.u a k) else 0 := by
    have hj := mem_above.mp hi
    rw [Chain.action]
    simp only [f, ite_eq_left hj, ite_eq_left (by omega : k < site i + 1)]
    rw [S.eigen a _ (site_mem i).1 (site_mem i).2]
    by_cases hc : site i = k+1
    · rw [ite_eq_left hc, show site i - 1 = k by omega, ite_eq_right (lt_irrefl _)]
      ring
    · rw [ite_eq_right hc, ite_eq_left (by omega : k < site i - 1)]
      ring
  obtain ⟨i,rfl⟩ := exists_site (by omega : 1 ≤ l) hl
  have hh := Chain.window_bound_at h hH f hs hr i (mem_above.mpr hk)
  rw [show f (site i) = S.u a (site i) from ite_eq_left hk, abs_neg, abs_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hM.edge _ (by omega)) (abs_nonneg _)) hH)

lemma below_bound (hM : Bounded D M)
    (h : ∀ i, 1 ≤ H * |(D.windowModes (below n k)).energy i - S.e a|)
    (hH : 0 ≤ H) (hk : k ≤ n) (hl : 1 ≤ l) (hlk : l < k) :
    |S.u a l| ≤ H * (M * |S.u a k|) := by
  let f := fun j => if j < k then S.u a j else 0
  have hs (i : Fin n) (hi : i ∉ below n k) : f (site i) = 0 :=
    ite_eq_right (mt mem_below.mpr hi)
  have hr (i : Fin n) (hi : i ∈ below n k) :
      D.action f (site i) - S.e a * f (site i) =
        if site i = k-1 then -(D.t (k-1) * S.u a k) else 0 := by
    have hj := mem_below.mp hi
    rw [Chain.action]
    simp only [f, ite_eq_left hj, ite_eq_left (by omega : site i - 1 < k)]
    rw [S.eigen a _ (site_mem i).1 (site_mem i).2]
    by_cases hc : site i = k-1
    · rw [ite_eq_left hc, show site i + 1 = k by omega, ite_eq_right (lt_irrefl _), hc]
      ring
    · rw [ite_eq_right hc, ite_eq_left (by omega : site i + 1 < k)]
      ring
  obtain ⟨i,rfl⟩ := exists_site hl (by omega : l ≤ n)
  have hh := Chain.window_bound_at h hH f hs hr i (mem_below.mpr hlk)
  rw [show f (site i) = S.u a (site i) from ite_eq_left hlk, abs_neg, abs_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (hM.edge _ (by omega)) (abs_nonneg _)) hH)

end Modes

end Mbl.Jacobi
