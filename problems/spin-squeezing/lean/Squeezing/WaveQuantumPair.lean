module

public import Squeezing.WaveQuantumBox

@[expose] public section

/-!
# Uniform nested estimates for a product of local factors
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {A B : Mode E} {X Y : Block E} {v : ℕ → ℕ → E}
variable {l k : ℕ} {R s c d : ℝ}

theorem nested_add {Z : Type*} [Ring Z] (xs : List Z) (x y : Z) :
    nested xs (x+y) = nested xs x + nested xs y := by
  induction xs generalizing x y with
  | nil => rfl
  | cons a xs ih => rw [nested,nested,nested,bracket_add,ih]

theorem nested_scale (xs : List (Block E)) (z : ℂ) (x : Block E) :
    nested xs (z • x) = z • nested xs x := by
  induction xs generalizing x with
  | nil => rfl
  | cons a xs ih =>
    rw [nested,nested,←ih,bracket,bracket,smul_mul_assoc,mul_smul_comm,smul_sub]

structure NestedOn (R : ℝ) (k : ℕ) (c : ℝ) (X : Block E) : Prop where
  positive : 0 ≤ c
  bound : ∀ (xs : List (Bool × Bool)), xs.length ≤ k → ∀ l, edge R+k ≤ l →
    ∀ v, box l (nested (xs.map input) X v) ≤ c*factor R xs.length^xs.length*box l v

theorem NestedOn.grow (h : NestedOn R k c X) (hR : 0 < R) (hc : c ≤ d) :
    NestedOn R k d X := by
  refine ⟨h.positive.trans hc,?_⟩
  intro xs hx l hl v
  exact (h.bound xs hx l hl v).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (pow_nonneg (factor_nonneg hR _) _)) (box_nonneg _ _))

theorem NestedOn.add (h : NestedOn R k c X) (g : NestedOn R k d Y) :
    NestedOn R k (c+d) (X+Y) := by
  refine ⟨add_nonneg h.positive g.positive,?_⟩
  intro xs hx l hl v
  rw [nested_add,LinearMap.add_apply,add_mul,add_mul]
  exact (box_add _ _ _).trans (add_le_add (h.bound xs hx l hl v) (g.bound xs hx l hl v))

theorem NestedOn.scale (h : NestedOn R k c X) (z : ℂ) :
    NestedOn R k (‖z‖*c) (z • X) := by
  refine ⟨mul_nonneg (norm_nonneg _) h.positive,?_⟩
  intro xs hx l hl v
  rw [nested_scale,LinearMap.smul_apply,box_smul,mul_assoc ‖z‖ c,mul_assoc ‖z‖]
  exact mul_le_mul_of_nonneg_left (h.bound xs hx l hl v) (norm_nonneg _)

theorem NestedOn.real (h : NestedOn R k c X) (z : ℝ) :
    NestedOn R k (|z| * c) ((z:ℂ) • X) := by
  simpa only [Complex.norm_real,Real.norm_eq_abs] using h.scale z

theorem local_pair (hR : 8 ≤ R) (hk : (k:ℝ) ≤ R/4)
    (h : Local R k c A) (g : Local R k d B) : NestedOn R k (c*d) (pair A B) := by
  refine ⟨mul_nonneg h.positive g.positive,?_⟩
  intro xs hx l hl v
  have hp : 0 < R := by linarith
  have ht := length_select xs
  rw [nested_pair]
  apply (box_pair _ _ (h.bound hR hk _ (by omega) hl) (g.bound hR hk _ (by omega) hl) v).trans
  · exact mul_le_mul_of_nonneg_right (split_factor hp ht h.positive g.positive) (box_nonneg _ _)
  · exact mul_nonneg h.positive (pow_nonneg (factor_nonneg hp _) _)
  exact mul_nonneg g.positive (pow_nonneg (factor_nonneg hp _) _)

end Squeezing.WaveQuantum
