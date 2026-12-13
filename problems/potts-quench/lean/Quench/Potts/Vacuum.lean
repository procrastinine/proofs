module

public import Quench.Potts.Generator
public import Quench.Matrices.Balanced

/-!
# The finite-volume vacuum

The same strictly positive vector minimizes the Hamiltonian and maximizes
the action of each row. The choice of reference weight 1 has no effect on
the other weights or the normalization.
-/

@[expose] public section
noncomputable section

open Matrix Finset
namespace Quench.Potts

variable {C J : Type*} [Fintype C] [DecidableEq C] [Fintype J] [DecidableEq J]

omit [Fintype C] in
theorem δ_nonneg (a b : C) : 0 ≤ δ a b := by unfold δ; split <;> norm_num

omit [DecidableEq J] in
theorem T_pos (s : Equiv.Perm J) {r : ℝ} (h : 0 < r) (b a : J → C) :
    0 < T s r b a := by
  have hq : 0 ≤ q C := Nat.cast_nonneg _
  exact prod_pos fun i _ => mul_pos (add_pos_of_nonneg_of_pos (δ_nonneg _ _) h)
    (add_pos_of_pos_of_nonneg one_pos (mul_nonneg (mul_nonneg hq h.le) (δ_nonneg _ _)))

theorem G_nonneg (s : Equiv.Perm J) (b a : J → C) : 0 ≤ G s b a := by
  rw [G_apply]
  have hq : 0 ≤ q C := Nat.cast_nonneg _
  exact sum_nonneg fun i _ => add_nonneg (prod_nonneg (fun _ _ => δ_nonneg _ _))
    (mul_nonneg (mul_nonneg hq (δ_nonneg _ _)) (δ_nonneg _ _))

theorem G_transpose (s : Equiv.Perm J) :
    (G s : Matrix (J → C) (J → C) ℝ)ᵀ = G s := by
  ext b a
  rw [transpose_apply, G_apply, G_apply]
  refine sum_congr rfl fun i _ => ?_
  have h : recolour i a b = recolour i b a :=
    prod_congr rfl fun _ _ => δ_symm _ _
  by_cases hb : a = b
  · subst a
    rfl
  · rw [h, show δ a b = 0 from ite_eq_right hb, show δ b a = 0 from ite_eq_right (Ne.symm hb)]
    simp

/-- A choice of a common ground vector. No scale is fixed. -/
structure Vacuum (s : Equiv.Perm J) (C : Type*) [Fintype C] [DecidableEq C] where
  x : (J → C) → ℝ
  pos : ∀ i, 0 < x i
  eig : ∃ a : ℝ, T s 1 *ᵥ x = a • x

variable [Nonempty C] {s : Equiv.Perm J}

theorem vacuum_exists (s : Equiv.Perm J) : Nonempty (Vacuum s C) := by
  obtain ⟨x, a, hx, _, he⟩ :=
    Perron.exists_positive (T_pos (C := C) s (r := 1) one_pos)
  exact ⟨⟨x, hx, a, he⟩⟩

namespace Vacuum

variable (Ω : Vacuum s C)

def value (A : Matrix (J → C) (J → C) ℝ) : ℝ :=
  (Ω.x ⬝ᵥ (A *ᵥ Ω.x)) / (Ω.x ⬝ᵥ Ω.x)

theorem norm_pos : 0 < Ω.x ⬝ᵥ Ω.x :=
  sum_pos (fun i _ => mul_pos (Ω.pos i) (Ω.pos i)) univ_nonempty

theorem of_eigen {A : Matrix (J → C) (J → C) ℝ} {a : ℝ} (ha : A *ᵥ Ω.x = a • Ω.x) :
    Ω.value A = a := by
  rw [value, ha, dotProduct_smul, smul_eq_mul, mul_div_cancel_right₀ _ Ω.norm_pos.ne']

theorem commuting {A : Matrix (J → C) (J → C) ℝ}
    (h : T s 1 * A = A * T s 1) : A *ᵥ Ω.x = Ω.value A • Ω.x := by
  obtain ⟨a, he⟩ := Ω.eig
  obtain ⟨b, hb⟩ := Perron.commute (T_pos s one_pos) Ω.pos he h
  rw [Ω.of_eigen hb, hb]

/-- Perron normalization as a function of the weight. -/
def growth (r : ℝ) : ℝ := Ω.value (T s r)

theorem right {r : ℝ} (hr : 0 ≤ r) : T s r *ᵥ Ω.x = Ω.growth r • Ω.x :=
  Ω.commuting (T_commute s hr zero_le_one)

theorem left {r : ℝ} (hr : 0 < r) : (T s r)ᵀ *ᵥ Ω.x = Ω.growth r • Ω.x := by
  have he := Ω.commuting (T_commute_transpose s hr zero_le_one).symm
  exact (Perron.same_value Ω.pos (Ω.right hr.le) he).symm ▸ he

theorem growth_zero : Ω.growth 0 = 1 := by
  apply Ω.of_eigen
  rw [T_zero, one_mulVec, one_smul]

theorem growth_pos {r : ℝ} (hr : 0 < r) : 0 < Ω.growth r := by
  obtain ⟨i⟩ := (inferInstance : Nonempty (J → C))
  have h := Perron.positive_mulVec (T_pos s hr) (fun j => (Ω.pos j).le) ⟨i, Ω.pos i⟩ i
  rw [Ω.right hr.le, Pi.smul_apply, smul_eq_mul] at h
  exact pos_of_mul_pos_left h (Ω.pos i).le

theorem shift_invariant : shift s *ᵥ Ω.x = Ω.x := by
  have he := Ω.commuting (T_shift s 1).symm
  have ht : (shift s)ᵀ *ᵥ Ω.x = Ω.value (shift s) • Ω.x := by
    have h₀ : (shift s)ᵀ * T s 1 = T s 1 * (shift s : Matrix (J → C) (J → C) ℝ)ᵀ := by
      have hl : (shift s : Matrix (J → C) (J → C) ℝ)ᵀ * shift s = 1 := by
        rw [shift_transpose]; exact shift_inverse s.symm
      have hr : (shift s : Matrix (J → C) (J → C) ℝ) * (shift s)ᵀ = 1 := by
        rw [shift_transpose]; exact shift_inverse s
      calc
        _ = (shift s)ᵀ * T s 1 * (shift s * (shift s)ᵀ) := by rw [hr, mul_one]
        _ = _ := by
          rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (T s 1), ← T_shift,
            ← Matrix.mul_assoc, hl, one_mul]
    have ht := Ω.commuting h₀.symm
    rw [Perron.same_value Ω.pos he ht]
    exact ht
  have h : Ω.x = (Ω.value (shift s) * Ω.value (shift s)) • Ω.x := by
    calc
      _ = shift s *ᵥ ((shift s)ᵀ *ᵥ Ω.x) := by
        rw [mulVec_mulVec, shift_transpose, shift_inverse, one_mulVec]
      _ = _ := by rw [ht, mulVec_smul, he, smul_smul]
  obtain ⟨i⟩ := (inferInstance : Nonempty (J → C))
  have heq : (shift s *ᵥ Ω.x) i = Ω.x (i ∘ s) := by
    simp [mulVec, dotProduct, shift, ite_mul]
  rw [he, Pi.smul_apply, smul_eq_mul] at heq
  have hp := pos_of_mul_pos_left (heq.symm ▸ Ω.pos (i ∘ s)) (Ω.pos i).le
  have hi := congrFun h i
  simp only [Pi.smul_apply, smul_eq_mul] at hi
  have h1 := mul_right_cancel₀ (Ω.pos i).ne' ((one_mul _).trans hi)
  have h2 : Ω.value (shift s) = 1 := by nlinarith
  rw [he, h2, one_smul]

theorem generator : G s *ᵥ Ω.x = Ω.value (G s) • Ω.x :=
  Ω.commuting (G_commute s zero_le_one).symm

def energy : ℝ := 2 * Fintype.card J - Ω.value (G s)

theorem stationary : H s *ᵥ Ω.x = Ω.energy • Ω.x := by
  have he := Ω.generator
  conv_lhs at he => rw [G, sub_mulVec, smul_mulVec, one_mulVec]
  rw [energy, sub_smul, ← he, sub_sub_cancel]

/-- The bottom of the spectrum, as a sharp quadratic-form inequality. -/
theorem ground (y : (J → C) → ℝ) :
    Ω.energy * (y ⬝ᵥ y) ≤ y ⬝ᵥ (H s *ᵥ y) := by
  have ht : (G s)ᵀ *ᵥ Ω.x = Ω.value (G s) • Ω.x := by rw [G_transpose, Ω.generator]
  have h := Perron.form_bound (G_nonneg s) Ω.pos Ω.generator ht y
  conv_lhs at h => rw [G, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul]
  unfold energy
  linarith

end Vacuum
end Quench.Potts
end
