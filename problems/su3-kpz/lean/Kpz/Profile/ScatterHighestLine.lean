import Kpz.Profile.ScatterPrimitive

/-!
# Uniqueness of the rectangular highest line

Testing a highest vector against words with a fixed highest bra gives
the same recursion as the two-order comparison, now with zero constant
coefficient. Cyclicity makes the tests separating. Consequently every
vector with these highest-weight equations is proportional to the
distinguished vector.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Kpz.Lax
open scoped ComplexOrder

namespace Kpz.Profile.Scatter

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d a s : ℕ}
  {X : Matrix (Fin d) (Fin d) (Matrix ι ι ℂ)}
  {ξ η : ι → ℂ} {b : Fin d → ℂ}

lemma Extremal.vector_add (h : Extremal X ξ b) (g : Extremal X η b) :
    Extremal X (ξ + η) b where
  diag i := by rw [mulVec_add, h.diag, g.diag, smul_add]
  kill i j hij := by rw [mulVec_add, h.kill i j hij, g.kill i j hij, zero_add]

lemma Extremal.vector_smul (c : ℂ) (h : Extremal X ξ b) : Extremal X (c • ξ) b where
  diag i := by rw [mulVec_smul, h.diag, smul_comm c]
  kill i j hij := by rw [mulVec_smul, h.kill i j hij, smul_zero]

def mixedState (ξ η : ι → ℂ) : Matrix ι ι ℂ →+ ℂ where
  toFun A := star ξ ⬝ᵥ A *ᵥ η
  map_zero' := by simp
  map_add' := by intro A B; rw [add_mulVec, dotProduct_add]

namespace RectangleModule

variable (R : RectangleModule ι d a s)

def linearPencil : Pencil (Fin d) (Matrix ι ι ℂ) := ⟨R.X, 0⟩

lemma linear_RTT : RTT R.linearPencil.S R.linearPencil.C := by
  constructor
  · exact R.bracket
  · intro i j k l
    simp [linearPencil]
  intro i j k l
  simp [linearPencil]

lemma highest_mixed (hη : Extremal R.X η (fun i => (level a s i : ℂ)))
    (hn : star R.ξ ⬝ᵥ η = 1) :
    R.linearPencil.Highest (mixedState R.ξ η)
      (pencilWeight (fun i => (level a s i : ℂ)) 0) := by
  constructor
  · change star R.ξ ⬝ᵥ (1 : Matrix ι ι ℂ) *ᵥ η = 1
    rwa [one_mulVec]
  · rintro ⟨m, i, j⟩ hij Z
    cases m
    · change star R.ξ ⬝ᵥ (R.X i j * Z) *ᵥ η =
        (if i = j then (level a s i : ℂ) else 0) * (star R.ξ ⬝ᵥ Z *ᵥ η)
      change i ≤ j at hij
      rw [← mulVec_mulVec, ← R.toPrimitive.star_entry j i, ← dot_mulVec_conj]
      rcases hij.eq_or_lt with he | hl
      · subst j
        rw [R.toPrimitive.highest.diag, star_smul, smul_dotProduct, smul_eq_mul,
          ite_eq_left rfl]
        simp
      rw [R.toPrimitive.highest.kill j i hl, star_zero, zero_dotProduct, ite_eq_right hl.ne,
        zero_mul]
    simp [linearPencil, Pencil.entry, pencilWeight]
  rintro ⟨m, i, j⟩ hij Z
  cases m
  · change star R.ξ ⬝ᵥ (Z * R.X i j) *ᵥ η = 0
    rw [← mulVec_mulVec, hη.kill i j hij, mulVec_zero, dotProduct_zero]
  simp [linearPencil, Pencil.entry]

def unseen (v : ι → ℂ) : Submodule ℂ (ι → ℂ) where
  carrier := {y | ∀ w, star y ⬝ᵥ R.linearPencil.word w *ᵥ v = 0}
  zero_mem' := by intro w; simp
  add_mem' := by
    intro y z hy hz w
    rw [star_add, add_dotProduct, hy w, hz w, add_zero]
  smul_mem' := by
    intro c y hy w
    rw [star_smul, smul_dotProduct, hy w, smul_zero]

lemma unseen_stable (v : ι → ℂ) : Stable (R.unseen v) R.X := by
  intro i j y hy w
  rw [dot_mulVec_conj, R.toPrimitive.star_entry, mulVec_mulVec]
  have h := hy (⟨.linear, j, i⟩ :: w)
  rw [Pencil.word_cons] at h
  exact h

lemma highest_normalized (hη : Extremal R.X η (fun i => (level a s i : ℂ)))
    (hn : star R.ξ ⬝ᵥ η = 1) : η = R.ξ := by
  have he := Pencil.equal_moments R.linear_RTT R.linear_RTT (R.highest_mixed hη hn)
    (R.highest_mixed R.toPrimitive.highest R.unit)
  have h : R.ξ ∈ R.unseen (η - R.ξ) := by
    intro w
    rw [mulVec_sub, dotProduct_sub, sub_eq_zero]
    exact he w
  have hk := R.cyclic _ h (R.unseen_stable _) (η - R.ξ)
  have h₀ := hk []
  rw [Pencil.word_nil, one_mulVec] at h₀
  exact sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp h₀)

theorem highest_line (hη : Extremal R.X η (fun i => (level a s i : ℂ))) :
    η = (star R.ξ ⬝ᵥ η) • R.ξ := by
  have h := hη.vector_add (R.toPrimitive.highest.vector_smul (1 - star R.ξ ⬝ᵥ η))
  have he := R.highest_normalized h (by
    rw [dotProduct_add, dotProduct_smul, R.unit, smul_eq_mul, mul_one, add_sub_cancel])
  rw [sub_smul, one_smul] at he
  exact sub_eq_zero.mp (by
    rw [← add_right_cancel_iff (a := R.ξ)]
    convert he using 1 <;> abel)

end RectangleModule

end Kpz.Profile.Scatter
