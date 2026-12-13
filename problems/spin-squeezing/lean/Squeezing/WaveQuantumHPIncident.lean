module

public import Squeezing.WaveQuantumHPDual

@[expose] public section

/-!
# Symmetry and locality of the bond error on finite sequences
-/

noncomputable section
namespace Squeezing.WaveQuantum
open Finset

namespace Spin
open scoped InnerProductSpace ENNReal
open Complex (I)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {ι : Type*} {e : HilbertBasis (Config ι) ℂ E}
variable {A B : Observable ι ℂ} {X Y : E →L[ℂ] E} {K : ℝ}

namespace HP
variable {i j : ι} {α β : ℕ → ℕ} {f g : ℕ → ℝ} {M : ℕ}

variable {u v : Config ι → ℂ} {a b L R : ℝ} {k r : ℕ}

variable {l : ι} {w : Config ι → ℝ} {c d : ℝ}

variable {J U : ℝ}

open Function (HasFiniteSupport)
variable {D F : Observable ι ℂ}

def Away (i j : ι) (A : Observable ι ℂ) :=
  ∀ l, i ≠ l → j ≠ l → ∀ α f, Commute A (shift l α f)

theorem Away.matrix_commute (h : Away i j A) (hil : i ≠ l) (hjl : j ≠ l) (M : ℕ) (a : Axis) :
    Commute A (matrix M l a) :=
  (normalized_other (h l hil hjl _ _).symm (h l hil hjl _ _).symm
    (h l hil hjl _ _).symm M a).symm

theorem Away.free_commute (h : Away i j A) (hil : i ≠ l) (hjl : j ≠ l) (a : Bool) :
    Commute A (freeField l a) := by
  rw [freeField,free,quadrature,map_add,map_smul,map_smul,letter,letter,onSite_raise,onSite_lower]
  exact ((h l hil hjl _ _).smul_right _).add_right ((h l hil hjl _ _).smul_right _)

theorem Away.add (h : Away i j A) (h' : Away i j B) : Away i j (A+B) :=
  fun l hi hj α f => (h l hi hj α f).add_left (h' l hi hj α f)

theorem Away.sub (h : Away i j A) (h' : Away i j B) : Away i j (A-B) :=
  fun l hi hj α f => (h l hi hj α f).sub_left (h' l hi hj α f)

theorem Away.mul (h : Away i j A) (h' : Away i j B) : Away i j (A*B) :=
  fun l hi hj α f => (h l hi hj α f).mul_left (h' l hi hj α f)

theorem Away.scale (h : Away i j A) (z : ℂ) : Away i j (z • A) :=
  fun l hi hj α f => (h l hi hj α f).smul_left _

theorem mult_away (h : ∀ l, i ≠ l → j ≠ l → ∀ α m, w (jump l α m)=w m) :
    Away i j (mult w) := by
  intro l hi hj α f
  apply LinearMap.ext
  intro v
  funext m
  rw [mul_apply_eq_comp,mul_apply_eq_comp,mult_apply,shift_apply,shift_apply,mult_apply,
    h l hi hj,mul_left_comm]

theorem mask_away (i j : ι) (R : ℝ) (r : ℕ) : Away i j (mult (mask i j R r)) := by
  apply mult_away
  intro l hi hj α m
  rw [mask,mask,jump_other (Ne.symm hi),jump_other (Ne.symm hj)]

theorem free_away (hl : l=i ∨ l=j) (a : Bool) : Away i j (freeField l a) := by
  intro x hi hj α f
  have hx : l ≠ x := hl.elim (fun h => h.symm ▸ hi) (fun h => h.symm ▸ hj)
  rw [freeField,free,quadrature,map_add,map_smul,map_smul,letter,letter,onSite_raise,onSite_lower]
  exact ((shift_other hx _ _ _ _).smul_left _).add_left ((shift_other hx _ _ _ _).smul_left _)

theorem actual_away (hm : 0 < M) (hl : l=i ∨ l=j) (a : Bool) : Away i j (actual M l a) := by
  intro x hi hj α f
  have hx : l ≠ x := hl.elim (fun h => h.symm ▸ hi) (fun h => h.symm ▸ hj)
  rw [actual_formula hm]
  exact (normalized_other (shift_other hx _ _ _ _) (shift_other hx _ _ _ _)
    (shift_other hx _ _ _ _) M (axis a)).smul_left _

theorem cross_away (hm : 0 < M) (i j : ι) (a : Bool) : Away i j (cross M i j a) :=
  ((actual_away hm (.inl rfl) a).mul (actual_away hm (.inr rfl) a)).sub
    ((free_away (.inl rfl) a).mul (free_away (.inr rfl) a))

theorem raw_away (hm : 0 < M) (i j : ι) (J U : ℝ) : Away i j (raw M i j J U) := by
  have hx : Away i j (mult (remainder M i j)) := by
    apply mult_away
    intro l hi hj α m
    rw [remainder,remainder,jump_other (Ne.symm hi),jump_other (Ne.symm hj)]
  exact ((hx.add (cross_away hm i j false)).scale _).add ((cross_away hm i j true).scale _)

theorem Away.residual (h : Away i j A) (R : ℝ) (r : ℕ) : Away i j (residual i j R r A) :=
  h.sub (((mask_away i j R r).mul h).mul (mask_away i j R r))

theorem cross_dual (hm : 0 < M) (i j : ι) (a : Bool) : Dual (cross M i j a) (cross M i j a) := by
  have ha : Commute (actual M i a) (actual M j a) := by
    by_cases h : i=j
    · subst j
      exact Commute.refl _
    rw [actual_formula hm j]
    exact ((actual_away hm (show i=i ∨ i=i from .inl rfl) a).matrix_commute h h M _).smul_right _
  have hf : Commute (freeField i a) (freeField j a) := by
    by_cases h : i=j
    · subst j
      exact Commute.refl _
    exact (free_away (show i=i ∨ i=i from .inl rfl) a).free_commute h h _
  exact ((actual_dual hm _ _).product (actual_dual hm _ _) ha).sub
    ((free_dual _ _).product (free_dual _ _) hf)

theorem raw_dual (hm : 0 < M) (i j : ι) (J U : ℝ) : Dual (raw M i j J U) (raw M i j J U) :=
  (((mult_dual _).add (cross_dual hm i j false)).real _).add ((cross_dual hm i j true).real _)

theorem Dual.residual (h : Dual A A) (i j : ι) (R : ℝ) (r : ℕ) :
    Dual (residual i j R r A) (residual i j R r A) :=
  h.sub ((mult_dual _).sandwich h)

end HP
end Spin
end Squeezing.WaveQuantum
