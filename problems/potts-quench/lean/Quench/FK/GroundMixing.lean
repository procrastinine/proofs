module

public import Quench.FK.HeatMixing

/-!
# A ground-state spin correlation controls the excited subspace

On a finite lattice with strictly positive fields the ground vector
has no zero coordinates. Dividing a vector by it therefore realizes
that vector by a bounded diagonal insertion. This converts the finite
Potts mixing bound into a comparison with a single collective spin.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

open Matrix Potts

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
theorem projection_bracket (x : X → ℝ) (M F G : Matrix X X ℝ) :
    bracket (Perron.projection x) M F G =
      ((Fᵀ *ᵥ x) ⬝ᵥ (M *ᵥ (G *ᵥ x))) / (x ⬝ᵥ x) := by
  rw [bracket, Matrix.mul_assoc, Matrix.mul_assoc, Perron.projection_trace,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x F,
    ← Matrix.mulVec_transpose]

variable [Nonempty X]

theorem projection_fluctuation {x : X → ℝ} {M : Matrix X X ℝ} (hx : ∀ i, 0 < x i)
    (hm : M *ᵥ x = x) (f : X → ℝ) (hf : (diagonal f *ᵥ x) ⬝ᵥ x = 0) :
    fluctuation (Perron.projection x) M (diagonal f) (diagonal f) =
      ((diagonal f *ᵥ x) ⬝ᵥ (M *ᵥ (diagonal f *ᵥ x))) / (x ⬝ᵥ x) := by
  simp only [fluctuation, projection_bracket, transpose_one, diagonal_transpose, one_mulVec,
    hm, hf, zero_div, zero_mul, sub_zero, div_self (Perron.norm_positive hx).ne', mul_one]

variable {J E C : Type*} [Fintype J] [DecidableEq J] [Fintype C] [DecidableEq C] [Nonempty C]
  {σ : C → ℝ} {x : (J → C) → ℝ} {M : Matrix (J → C) (J → C) ℝ}

namespace SpinControl

theorem orthogonal (h : SpinControl σ (Perron.projection x) M) (hx : ∀ i, 0 < x i)
    (hm : M *ᵥ x = x) : (diagonal (magnetization σ) *ᵥ x) ⬝ᵥ x = 0 := by
  have he := h.left
  rw [projection_bracket, diagonal_transpose, one_mulVec, hm,
    div_eq_zero_iff] at he
  exact he.resolve_right (Perron.norm_positive hx).ne'

theorem form (h : SpinControl σ (Perron.projection x) M)
    (hx : ∀ i, 0 < x i) (hm : M *ᵥ x = x)
    (y : (J → C) → ℝ) (hy : y ⬝ᵥ x = 0)
    {A : ℝ} (ha : 0 ≤ A) (hb : ∀ i, |y i / x i| ≤ A) :
    spinVariance σ * |y ⬝ᵥ (M *ᵥ y)| ≤
      (2 + 2 * (Fintype.card J : ℝ) * Fintype.card J) * A * A *
      ((diagonal (magnetization σ) *ᵥ x) ⬝ᵥ (M *ᵥ (diagonal (magnetization σ) *ᵥ x))) := by
  let f := fun i => y i / x i
  have he : diagonal f *ᵥ x = y := by
    funext i
    rw [Matrix.mulVec_diagonal]
    exact div_mul_cancel₀ _ (hx _).ne'
  have hf : (diagonal f *ᵥ x) ⬝ᵥ x = 0 := by rw [he, hy]
  have hc := h.bound (f := f) (g := f) ha ha hb hb
  rw [projection_fluctuation hx hm _ hf, he,
    projection_fluctuation hx hm _ (h.orthogonal hx hm),
    abs_div, abs_of_pos (Perron.norm_positive hx), ← mul_div_assoc, ← mul_div_assoc,
    div_le_div_iff_of_pos_right (Perron.norm_positive hx)] at hc
  exact hc

end SpinControl

namespace Network.Ground

variable [Fintype E] {P : Network J E} (Ω : Ground P C)

def magnet (σ : C → ℝ) := diagonal (magnetization σ) *ᵥ Ω.x

theorem magnet_orthogonal (hp : ∀ j, 0 < P.field j) (hq : 2 ≤ q C)
    (hσ : ∑ a, σ a = 0) : Ω.magnet σ ⬝ᵥ Ω.x = 0 :=
  (Ω.heat_control hp hq hσ le_rfl).orthogonal Ω.pos (Ω.stationary 0)

theorem magnet_bound (hp : ∀ j, 0 < P.field j) (hq : 2 ≤ q C)
    (hσ : ∑ a, σ a = 0) (y : (J → C) → ℝ) (hy : y ⬝ᵥ Ω.x = 0)
    {A : ℝ} (ha : 0 ≤ A) (hb : ∀ i, |y i / Ω.x i| ≤ A)
    {t : ℝ} (ht : 0 ≤ t) :
    spinVariance σ * |y ⬝ᵥ (P.heat C Ω.energy t *ᵥ y)| ≤
      (2 + 2 * (Fintype.card J : ℝ) * Fintype.card J) * A * A *
      (Ω.magnet σ ⬝ᵥ (P.heat C Ω.energy t *ᵥ Ω.magnet σ)) :=
  (Ω.heat_control hp hq hσ ht).form Ω.pos (Ω.stationary t) y hy ha hb

/-- The constant can depend on the finite network, vector and probe.
It is fixed for every Euclidean propagation time. -/
theorem magnet_controls (hp : ∀ j, 0 < P.field j) (hq : 2 ≤ q C)
    (hσ : ∑ a, σ a = 0) (hσ₀ : σ ≠ 0)
    (y : (J → C) → ℝ) (hy : y ⬝ᵥ Ω.x = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ, 0 ≤ t →
      |y ⬝ᵥ (P.heat C Ω.energy t *ᵥ y)| ≤
        K * (Ω.magnet σ ⬝ᵥ (P.heat C Ω.energy t *ᵥ Ω.magnet σ)) := by
  let A := 1 + ∑ i, |y i / Ω.x i|
  have ha : 0 < A := add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun _ _ => abs_nonneg _)
  have hb (i) : |y i / Ω.x i| ≤ A :=
    (single_le_sum (s := univ) (f := fun i => |y i / Ω.x i|)
      (fun _ _ => abs_nonneg _) (mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  have hv := variance_pos hσ₀
  refine ⟨(2 + 2 * (Fintype.card J : ℝ) * Fintype.card J) * A * A / spinVariance σ,
    by positivity, fun t ht => ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hv, mul_comm]
  exact Ω.magnet_bound hp hq hσ y hy ha.le hb ht

end Network.Ground

end Quench.FK
