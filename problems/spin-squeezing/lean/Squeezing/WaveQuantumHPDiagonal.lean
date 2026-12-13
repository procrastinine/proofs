module

public import Squeezing.WaveQuantumHPLetter

@[expose] public section

/-!
# Contractive diagonal factors in the spin fields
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

def mult (w : Config ι → ℝ) : Observable ι ℂ where
  toFun v := weight w v
  map_add' := weight_add w
  map_smul' z := weight_scale w z

theorem mult_apply (w : Config ι → ℝ) (v : Config ι → ℂ) (m : Config ι) :
    mult w v m = (w m:ℂ)*v m := rfl

theorem mult_site (i : ι) (f : Weight) : onSite i (diag f) = mult (fun m => f (m i)) := by
  rw [onSite_diag]
  apply LinearMap.ext
  intro v
  funext m
  rw [shift_apply,mult_apply,jump_id]

theorem mult_norm (hw : ∀ m, |w m| ≤ 1) (v : Config ι → ℂ) (m : Config ι) :
    ‖mult w v m‖ ≤ ‖v m‖ := by
  rw [mult_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (hw m)

theorem mult_limited (hw : ∀ m, |w m| ≤ 1) (hv : Limited v L) :
    Limited (mult w v) L := hv.dominate (mult_norm hw v)

theorem mult_weight {w' : Config ι → ℝ} (hw : ∀ m, |w m| ≤ 1)
    (hv : Limited (weight w' v) L) : Limited (weight w' (mult w v)) L := by
  have he : weight w' (mult w v) = mult w (weight w' v) :=
    funext fun _ => mul_left_comm _ _ _
  rw [he]
  exact mult_limited hw hv

theorem moves_mult (i j : ι) (w : Config ι → ℝ) : Moves i j 0 (mult w) := by
  intro v L hv
  rw [add_zero]
  exact fun m hm => hv m (fun he => hm (by simp [mult_apply,he]))

theorem relative_mult (hw : ∀ m, |w m| ≤ load M i j m) : Relative M i j 1 (mult w) := by
  refine ⟨zero_le_one,Moves.mono (moves_mult i j w) (by norm_num),?_⟩
  intro v L _ hv
  rw [one_mul]
  apply hv.dominate
  intro m
  rw [mult_apply,norm_mul,Complex.norm_real,Real.norm_eq_abs,weight_norm _ _ (load_pos _ _ _ _).le]
  exact mul_le_mul_of_nonneg_right (hw m) (norm_nonneg _)

theorem Letter.left (h : Letter M i j c A) (hw : ∀ m, |w m| ≤ 1) :
    Letter M i j c (mult w*A) := by
  refine ⟨h.pos,?_,?_,?_⟩
  · intro v L hv
    rw [mul_apply_eq_comp]
    exact (moves_mult i j w (h.moves hv)).mono (le_of_eq (add_zero _))
  · intro v L hL hv
    exact mult_limited hw (h.low hL hv)
  intro v L hL hv
  exact mult_weight hw (h.high hL hv)

theorem Letter.right (h : Letter M i j c A) (hw : ∀ m, |w m| ≤ 1) :
    Letter M i j c (A*mult w) := by
  refine ⟨h.pos,?_,?_,?_⟩
  · intro v L hv
    rw [mul_apply_eq_comp]
    exact h.moves ((moves_mult i j w hv).mono (le_of_eq (add_zero _)))
  · intro v L hL hv
    exact h.low hL (mult_weight hw hv)
  intro v L hL hv
  exact h.high hL (mult_weight hw hv)

theorem root_contraction {s : ℝ} (hs : 0 < s) (n : ℕ) :
    |Real.sqrt (1-((n:ℤ):ℝ)/(2*s))| ≤ 1 := by
  rw [abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_le_iff]
  push_cast
  exact ⟨zero_le_one,by rw [one_pow]; exact sub_le_self _ (by positivity)⟩

theorem letter_physical (M : ℕ) (hl : l=i ∨ l=j) (a : Bool) {s : ℝ} (hs : 0 < s) :
    Letter M i j 4 (onSite l (physical s a)) := by
  rw [physical,quadrature,map_add,map_smul,map_smul,spin,spin,map_mul,map_mul,root,mult_site]
  apply ((((letter_down M hl).left (fun m => root_contraction hs (m l))).scale _).add
    (((letter_up M hl).right (fun m => root_contraction hs (m l))).scale _)).grow
  rw [norm_star]
  linarith [phase_norm a]

end HP
end Spin
end Squeezing.WaveQuantum
