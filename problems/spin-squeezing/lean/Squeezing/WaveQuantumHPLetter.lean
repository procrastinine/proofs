module

public import Squeezing.WaveQuantumHPRelative
public import Squeezing.WaveQuantumField

@[expose] public section

/-!
# Weighted bounds for the canonical creation and annihilation operators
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

theorem jump_load (i j l : ι) (M : ℕ) (m : Config ι)
    (h : ∀ n : ℕ, (n:ℝ) ≤ (α n:ℝ)+1) :
    halfLoad M i j m ≤ 2*halfLoad M i j (jump l α m) := by
  have he (o : ι) : (m o:ℝ) ≤ (jump l α m o:ℝ)+1 := by
    by_cases hol : l=o
    · subst o
      rw [jump_at]
      exact h _
    rw [jump_other hol]
    exact le_add_of_nonneg_right zero_le_one
  rw [←sq_le_sq₀ (halfLoad_nonneg _ _ _ _) (mul_nonneg (by norm_num) (halfLoad_nonneg _ _ _ _)),
    mul_pow,halfLoad_sq,halfLoad_sq]
  have h1 := load_one M i j (jump l α m)
  unfold load at *
  linarith [he i,he j]

theorem letter_shift (M : ℕ) (i j l : ι)
    (hi : Set.InjOn (jump l α) {m | f (m l) ≠ 0})
    (h : ∀ n : ℕ, (n:ℝ) ≤ (α n:ℝ)+1)
    (hf : ∀ m : Config ι, |f (m l)| ≤ halfLoad M i j (jump l α m)) :
    Letter M i j 2 (shift l α f) := by
  have ha (v : Config ι → ℂ) (m : Config ι) (hm : shift l α f v m ≠ 0) :
      f (m l) ≠ 0 := fun he => hm (by simp [shift_apply,he])
  refine ⟨by norm_num,moves_shift i j l f zero_le_one h,?_,?_⟩
  · intro v L _ hv
    apply hv.shift (f:=jump l α) (fun m hm n hn he => hi (ha v m hm) (ha v n hn) he)
    intro m
    rw [shift_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,weight_norm _ _
      (halfLoad_nonneg _ _ _ _),←mul_assoc]
    exact mul_le_mul_of_nonneg_right ((hf m).trans
      (le_mul_of_one_le_left (halfLoad_nonneg _ _ _ _) one_le_two)) (norm_nonneg _)
  intro v L _ hv
  have he (m : Config ι) (hm : weight (halfLoad M i j) (shift l α f v) m ≠ 0) :
      f (m l) ≠ 0 := ha v m (fun he => hm (by simp [weight,he]))
  apply hv.shift (f:=jump l α) (fun m hm n hn hmn => hi (he m hm) (he n hn) hmn)
  intro m
  rw [weight_norm _ _ (halfLoad_nonneg _ _ _ _),weight_norm _ _ (load_pos _ _ _ _).le,
    shift_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,←mul_assoc,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (mul_le_mul (jump_load i j l M m h) (hf m) (abs_nonneg _)
    (mul_nonneg (by norm_num) (halfLoad_nonneg _ _ _ _))).trans
  rw [mul_assoc,←sq,halfLoad_sq]

theorem load_single (M : ℕ) (hl : l=i ∨ l=j) (m : Config ι) : (m l:ℝ)+1 ≤ load M i j m := by
  unfold load
  have hi := Nat.cast_nonneg (α:=ℝ) (m i)
  have hj := Nat.cast_nonneg (α:=ℝ) (m j)
  rcases hl with rfl|rfl <;> linarith [Nat.cast_nonneg (α:=ℝ) M]

theorem letter_down (M : ℕ) (hl : l=i ∨ l=j) :
    Letter M i j 2 (onSite l down) := by
  rw [onSite_raise]
  apply letter_shift _ _ _ _ (fun _ _ _ _ he => raise_injective _ he)
    (fun n => by push_cast; linarith)
  intro m
  rw [abs_of_nonneg (Real.sqrt_nonneg _),halfLoad]
  apply Real.sqrt_le_sqrt
  apply le_trans _ (load_single M hl _)
  rw [jump_at,Nat.cast_succ]
  linarith

theorem letter_up (M : ℕ) (hl : l=i ∨ l=j) :
    Letter M i j 2 (onSite l up) := by
  rw [onSite_lower]
  apply letter_shift _ _ _ _ (lower_inj _ (by simp))
    (fun n => by exact_mod_cast (by omega : n ≤ n-1+1))
  intro m
  rw [abs_of_nonneg (Real.sqrt_nonneg _),halfLoad]
  apply Real.sqrt_le_sqrt
  apply le_trans _ (load_single M hl _)
  rw [jump_at]
  exact_mod_cast (by omega : m l ≤ m l-1+1)

theorem letter_free (M : ℕ) (hl : l=i ∨ l=j) (a : Bool) :
    Letter M i j 4 (onSite l (free a)) := by
  rw [free,quadrature,map_add,map_smul,map_smul,letter,letter]
  apply (((letter_down M hl).scale _).add ((letter_up M hl).scale _)).grow
  rw [norm_star]
  linarith [phase_norm a]

end HP
end Spin
end Squeezing.WaveQuantum
