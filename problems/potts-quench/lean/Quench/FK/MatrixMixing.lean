module

public import Quench.FK.Magnetization
public import Quench.FK.Signs

/-!
# A bound on arbitrary diagonal insertions at two cuts

The row sums and their common partition function are left unnormalised.
This lets the comparison pass through any entrywise limit of finite
time meshes, including a zero-temperature limit.
-/

@[expose] public section
noncomputable section
open Finset
open scoped Classical

namespace Quench.FK

open Matrix Potts

variable {V E C J : Type*} [Fintype J] [DecidableEq J]
  [Fintype C] [DecidableEq C]

/-- Comparison of every pair of diagonal insertions with a collective
spin, at specified kernels on the two arcs joining the cuts. -/
structure SpinControl (σ : C → ℝ) (L R : Matrix (J → C) (J → C) ℝ) : Prop where
  left : bracket L R (diagonal (magnetization σ)) 1 = 0
  right : bracket L R 1 (diagonal (magnetization σ)) = 0
  bound : ∀ {f g : (J → C) → ℝ} {A B : ℝ}, 0 ≤ A → 0 ≤ B →
    (∀ c, |f c| ≤ A) → (∀ c, |g c| ≤ B) →
    spinVariance σ * |fluctuation L R (diagonal f) (diagonal g)| ≤
      (2 + 2 * (Fintype.card J : ℝ) * Fintype.card J) * A * B *
        fluctuation L R (diagonal (magnetization σ)) (diagonal (magnetization σ))

namespace Represents

variable [Fintype V] [DecidableEq V] {L R : Matrix (J → C) (J → C) ℝ}
  {P : Model V E} {r : Setoid V} {T : Finset E} {p z : J → V × V} {d : ℝ}

def face (p : J → V × V) (j : J) := (p j).1

abbrev intact (r : Setoid V) (p z : J → V × V) := r ⊔ (links p univ ⊔ links z univ)

omit [Fintype V] [DecidableEq V] [DecidableEq J] [Fintype C] in
theorem cut_diag (p : J → V × V) (f : (J → C) → ℝ) (c : V → C) :
    cutValue p (diagonal f) c =
      if links p univ ≤ Setoid.ker c then f (c ∘ face p) else 0 := by
  simp only [cutValue, diagonal_apply, links_le, Setoid.ker_def, mem_univ, forall_const,
    funext_iff, Function.comp_def, face]

theorem diagonal_total (h : Represents L R P r T p z d) (hc : P.q = q C)
    (f g : (J → C) → ℝ) :
    bracket L R (diagonal f) (diagonal g) =
      d * P.Z (intact r p z) T *
        P.spinMean (intact r p z) T (fun c => f (c ∘ face p) * g (c ∘ face z)) := by
  rw [h, Model.spinMean, Model.spin_partition _ _ _ hc, mul_assoc, mul_div_cancel₀ _ (P.Z_pos _ _).ne',
    intact, ← P.impose]
  refine congrArg (d * ·) (congrArg (P.spinTotal r T) (funext fun c => ?_))
  rw [cut_diag, cut_diag]
  by_cases hp : links p univ ≤ Setoid.ker c <;> by_cases hz : links z univ ≤ Setoid.ker c <;>
    simp [sup_le_iff, hp, hz]

theorem diag_left (h : Represents L R P r T p z d) (hc : P.q = q C) (f : (J → C) → ℝ) :
    bracket L R (diagonal f) 1 =
      d * P.Z (intact r p z) T * P.spinMean (intact r p z) T (fun c => f (c ∘ face p)) := by
  simpa using h.diagonal_total hc f (fun _ => 1)

theorem diag_right (h : Represents L R P r T p z d) (hc : P.q = q C) (g : (J → C) → ℝ) :
    bracket L R 1 (diagonal g) =
      d * P.Z (intact r p z) T * P.spinMean (intact r p z) T (fun c => g (c ∘ face z)) := by
  simpa using h.diagonal_total hc (fun _ => 1) g

theorem diag_one (h : Represents L R P r T p z d) (hc : P.q = q C) :
    bracket L R 1 1 = d * P.Z (intact r p z) T := by
  have he := h.diag_left hc (fun _ => 1)
  rw [Model.spinMean, Model.spin_partition _ _ _ hc, div_self (P.Z_pos _ _).ne', mul_one] at he
  simpa using he

theorem diag_cov (h : Represents L R P r T p z d) (hc : P.q = q C)
    (f g : (J → C) → ℝ) :
    fluctuation L R (diagonal f) (diagonal g) =
      (d * P.Z (intact r p z) T)^2 *
        P.spinCov (intact r p z) T (fun c => f (c ∘ face p)) (fun c => g (c ∘ face z)) := by
  rw [fluctuation, h.diagonal_total hc, h.diag_left hc, h.diag_right hc,
    h.diag_one hc, Model.spinCov]
  ring

theorem control [Nonempty C] [DecidableEq E] (h : Represents L R P r T p z d)
    (hc : P.q = q C) (hq : 2 ≤ P.q) {σ : C → ℝ} (hσ : ∑ a, σ a = 0) :
    SpinControl σ L R := by
  refine ⟨?_, ?_, ?_⟩
  · rw [h.diag_left hc, P.magnetization_mean _ _ _ hc hσ, mul_zero]
  · rw [h.diag_right hc, P.magnetization_mean _ _ _ hc hσ, mul_zero]
  intro f g A B ha hb hf hg
  rw [h.diag_cov hc, h.diag_cov hc, abs_mul, abs_of_nonneg (sq_nonneg _),
    mul_left_comm (spinVariance σ), mul_left_comm (_ * A * B)]
  exact mul_le_mul_of_nonneg_left
    (P.collective_bound _ _ _ _ hc hq hσ ha hb hf hg) (sq_nonneg _)

end Represents

end Quench.FK
