module

public import Squeezing.WaveQuantumHPRange

@[expose] public section

/-!
# Occupation bounds for sums and products of local fields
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

def halfLoad (M : ℕ) (i j : ι) (m : Config ι) := Real.sqrt (load M i j m)

theorem halfLoad_nonneg (M : ℕ) (i j : ι) (m : Config ι) : 0 ≤ halfLoad M i j m :=
  Real.sqrt_nonneg _

theorem halfLoad_sq (M : ℕ) (i j : ι) (m : Config ι) :
    halfLoad M i j m ^ 2 = load M i j m := Real.sq_sqrt (load_pos _ _ _ _).le

theorem halfLoad_le (M : ℕ) (i j : ι) (m : Config ι) :
    halfLoad M i j m ≤ load M i j m := by
  have h := load_one M i j m
  rw [←sq_le_sq₀ (halfLoad_nonneg _ _ _ _) (load_pos _ _ _ _).le,halfLoad_sq,sq]
  exact le_mul_of_one_le_left (load_pos _ _ _ _).le h

theorem limited_lower (h : Limited (weight (load M i j) v) L) :
    Limited (weight (halfLoad M i j) v) L := by
  apply h.dominate
  intro m
  rw [weight_norm _ _ (halfLoad_nonneg _ _ _ _),weight_norm _ _ (load_pos _ _ _ _).le]
  exact mul_le_mul_of_nonneg_right (halfLoad_le _ _ _ _) (norm_nonneg _)

structure Letter (M : ℕ) (i j : ι) (c : ℝ) (A : Observable ι ℂ) : Prop where
  pos : 0 ≤ c
  moves : Moves i j 1 A
  low : ∀ {v : Config ι → ℂ} {L : ℝ}, 0 ≤ L →
    Limited (weight (halfLoad M i j) v) L → Limited (A v) (c*L)
  high : ∀ {v : Config ι → ℂ} {L : ℝ}, 0 ≤ L →
    Limited (weight (load M i j) v) L → Limited (weight (halfLoad M i j) (A v)) (c*L)

structure Relative (M : ℕ) (i j : ι) (c : ℝ) (A : Observable ι ℂ) : Prop where
  pos : 0 ≤ c
  moves : Moves i j 2 A
  bound : ∀ {v : Config ι → ℂ} {L : ℝ}, 0 ≤ L →
    Limited (weight (load M i j) v) L → Limited (A v) (c*L)

theorem weight_add (w : Config ι → ℝ) (u v : Config ι → ℂ) :
    weight w (u+v) = weight w u+weight w v := funext fun _ => mul_add _ _ _

theorem weight_scale (w : Config ι → ℝ) (z : ℂ) (v : Config ι → ℂ) :
    weight w (z • v) = z • weight w v := funext fun _ => mul_left_comm _ _ _

theorem Letter.add (h : Letter M i j c A) (h' : Letter M i j d B) : Letter M i j (c+d) (A+B) := by
  refine ⟨add_nonneg h.pos h'.pos,Moves.add h.moves h'.moves,?_,?_⟩
  · intro v L hL hv
    rw [LinearMap.add_apply,add_mul]
    exact (h.low hL hv).add (h'.low hL hv) (mul_nonneg h.pos hL) (mul_nonneg h'.pos hL)
  intro v L hL hv
  rw [LinearMap.add_apply,weight_add,add_mul]
  exact (h.high hL hv).add (h'.high hL hv) (mul_nonneg h.pos hL) (mul_nonneg h'.pos hL)

theorem Letter.scale (h : Letter M i j c A) (z : ℂ) : Letter M i j (‖z‖*c) (z • A) := by
  refine ⟨mul_nonneg (norm_nonneg _) h.pos,Moves.scale h.moves z,?_,?_⟩
  · intro v L hL hv
    rw [LinearMap.smul_apply,mul_assoc]
    exact (h.low hL hv).scale _
  intro v L hL hv
  rw [LinearMap.smul_apply,weight_scale,mul_assoc]
  exact (h.high hL hv).scale _

theorem Letter.sub (h : Letter M i j c A) (h' : Letter M i j d B) : Letter M i j (c+d) (A-B) := by
  have hh := h.add (h'.scale (-1))
  have hs : (-1:ℂ) • B = -B := by
    apply LinearMap.ext
    intro v
    funext m
    rw [LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,neg_one_mul]
    rfl
  rw [norm_neg,norm_one,one_mul,hs,←sub_eq_add_neg] at hh
  exact hh

theorem Letter.grow (h : Letter M i j c A) (he : c ≤ d) : Letter M i j d A := by
  refine ⟨h.pos.trans he,h.moves,?_,?_⟩
  · intro v L hL hv
    exact (h.low hL hv).mono (mul_nonneg h.pos hL) (mul_le_mul_of_nonneg_right he hL)
  intro v L hL hv
  exact (h.high hL hv).mono (mul_nonneg h.pos hL) (mul_le_mul_of_nonneg_right he hL)

theorem Letter.mul (h : Letter M i j c A) (h' : Letter M i j d B) : Relative M i j (c*d) (A*B) := by
  refine ⟨mul_nonneg h.pos h'.pos,by rw [←one_add_one_eq_two]; exact Moves.mul h.moves h'.moves,?_⟩
  intro v L hL hv
  rw [mul_apply_eq_comp,mul_assoc]
  exact h.low (mul_nonneg h'.pos hL) (h'.high hL hv)

theorem Letter.relative (h : Letter M i j c A) : Relative M i j c A :=
  ⟨h.pos,Moves.mono h.moves (by norm_num),fun hL hv => h.low hL (limited_lower hv)⟩

theorem Relative.add (h : Relative M i j c A) (h' : Relative M i j d B) :
    Relative M i j (c+d) (A+B) := by
  refine ⟨add_nonneg h.pos h'.pos,Moves.add h.moves h'.moves,?_⟩
  intro v L hL hv
  rw [LinearMap.add_apply,add_mul]
  exact (h.bound hL hv).add (h'.bound hL hv) (mul_nonneg h.pos hL) (mul_nonneg h'.pos hL)

theorem Relative.sub (h : Relative M i j c A) (h' : Relative M i j d B) :
    Relative M i j (c+d) (A-B) := by
  refine ⟨add_nonneg h.pos h'.pos,Moves.sub h.moves h'.moves,?_⟩
  intro v L hL hv
  rw [LinearMap.sub_apply,add_mul]
  exact (h.bound hL hv).sub (h'.bound hL hv) (mul_nonneg h.pos hL) (mul_nonneg h'.pos hL)

theorem Relative.scale (h : Relative M i j c A) (z : ℂ) : Relative M i j (‖z‖*c) (z • A) := by
  refine ⟨mul_nonneg (norm_nonneg _) h.pos,Moves.scale h.moves z,?_⟩
  intro v L hL hv
  rw [LinearMap.smul_apply,mul_assoc]
  exact (h.bound hL hv).scale _

theorem Relative.grow (h : Relative M i j c A) (he : c ≤ d) : Relative M i j d A :=
  ⟨h.pos.trans he,h.moves,fun hL hv =>
    (h.bound hL hv).mono (mul_nonneg h.pos hL) (mul_le_mul_of_nonneg_right he hL)⟩

end HP
end Spin
end Squeezing.WaveQuantum
