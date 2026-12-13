module

public import Mbl.LateTime.FrequencyRows
public import Mbl.Grain.Multiplier
public import Mbl.Memory.Plateau

/-!
# Dimension-free inversion of a commutator with a diagonal field

Each distinct energy supplies one column label for a Schur multiplier.
The sum of the inverse squared gaps controls the operator norm, even
when each energy has arbitrarily high multiplicity.
-/

@[expose] public section

noncomputable section

namespace Mbl.Localization.Heavy

open Matrix Finset Mbl.Memory
open scoped Matrix.Norms.L2Operator ComplexConjugate Topology


variable {I : Type*} [Fintype I] [DecidableEq I] {D : I → ℝ} {δ : ℝ}

/-- Separation between distinct energies. Degeneracies are permitted. -/
def Spacing (D : I → ℝ) (δ : ℝ) : Prop :=
  ∀ i j, D i ≠ D j → δ ≤ |D i - D j|

omit [Fintype I] [DecidableEq I] in
lemma spacing_on_range (hd : Spacing D δ) (x y : Set.range D) (hne : x ≠ y) :
    δ ≤ |x.val - y.val| := by
  obtain ⟨i,hi⟩ := x.property
  obtain ⟨j,hj⟩ := y.property
  rw [← hi, ← hj]
  exact hd _ _ (fun he => hne (Subtype.ext (hi.symm.trans (he.trans hj))))

omit [DecidableEq I] in
lemma inverse_row (hd : ∀ i j, i ≠ j → δ ≤ |D i - D j|) (hδ : 0 < δ)
    {g : I → ℂ} {β : ℝ} (hβ : 0 < β) (i : I)
    (hg : ∀ j, β * ‖g j‖ ≤ δ / |D i - D j|) :
    ∑ j, ‖g j‖^2 ≤ (2 / β)^2 := by
  classical
  have hm (i : I) : (univ.filter (fun j => D j = D i)).card ≤ 1 := by
    have hs : univ.filter (fun j => D j = D i) ⊆ {i} := by
      intro j hj
      apply mem_singleton.mpr
      by_contra h
      exact hδ.not_ge (by simpa only [(mem_filter.mp hj).2, sub_self, abs_zero] using hd j i h)
    exact (card_le_card hs).trans_eq (card_singleton _)
  have hh := LateTime.frequency_row (e := D) hδ
    (fun i j hij => hd i j (fun he => hij (congrArg _ he))) hm i
  have hs := (sum_le_sum (s := univ) fun j _ =>
    pow_le_pow_left₀ (mul_nonneg hβ.le (norm_nonneg _)) (hg j) 2).trans hh
  simp only [mul_pow, ← Finset.mul_sum, Nat.cast_one, mul_one] at hs
  rw [div_pow, le_div_iff₀ (by positivity), mul_comm]
  exact hs.trans_eq (by norm_num)

/-- Dividing a matrix by the nonzero diagonal energy differences,
with zero on the remaining entries, costs at most 2/δ in operator norm. -/
theorem divided_norm {B Y : Matrix I I ℂ} (hd : Spacing D δ) (hδ : 0 < δ)
    (hy : ∀ i j, Y i j = B i j / ((D i - D j : ℝ) : ℂ)) :
    ‖Y‖ ≤ (2 / δ) * ‖B‖ := by
  classical
  let g : I → Set.range D := fun j => ⟨D j,j,rfl⟩
  let f := fun i (k : Set.range D) => (((D i - k.val : ℝ) : ℂ))⁻¹
  refine Grain.schur_by_columns g (s := univ) (fun _ => mem_univ _) f
    (fun i j => ?_) (by positivity) (fun i => ?_)
  · rw [hy, div_eq_inv_mul]
  · refine inverse_row (D := fun x : Set.range D => x.val)
      (spacing_on_range hd) hδ hδ (g i) (g := f i) (fun j => ?_)
    simp only [f, g, norm_inv, Complex.norm_real, Real.norm_eq_abs, div_eq_mul_inv, le_refl]

/-- Pinching onto equal energies is contractive, including for
arbitrary degeneracies of the field. -/
theorem pinching (D : I → ℝ) (B : Matrix I I ℂ) :
    ‖invariantPart 1 D B‖ ≤ ‖B‖ := by
  let f := fun i k => if D i = k then (1 : ℂ) else 0
  rw [← one_mul ‖B‖]
  refine Grain.schur_by_columns D (s := univ.image D)
    (fun j => mem_image_of_mem _ (mem_univ _)) f ?_ zero_le_one (fun i => ?_)
  · intro i j
    simp [invariantPart, coords, f, ite_mul]
  · simp [f, apply_ite norm, ite_pow, mem_image_of_mem _ (mem_univ i)]

end Mbl.Localization.Heavy
