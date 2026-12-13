module

public import Squeezing.WaveQuantumHPTail

@[expose] public section

/-!
# Two-site occupation weights and tails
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

def load (M : ℕ) (i j : ι) (m : Config ι) : ℝ := (M:ℝ)+1+m i+m j

theorem load_one (M : ℕ) (i j : ι) (m : Config ι) : 1 ≤ load M i j m := by
  unfold load
  linarith [Nat.cast_nonneg (α:=ℝ) M, Nat.cast_nonneg (α:=ℝ) (m i), Nat.cast_nonneg (α:=ℝ) (m j)]

theorem load_pos (M : ℕ) (i j : ι) (m : Config ι) : 0 < load M i j m :=
  zero_lt_one.trans_le (load_one M i j m)

theorem load_swap (M : ℕ) (i j : ι) (m : Config ι) : load M i j m = load M j i m := by
  unfold load
  ring

def weight (w : Config ι → ℝ) (v : Config ι → ℂ) (m : Config ι) := (w m:ℂ)*v m

theorem weight_norm {w : Config ι → ℝ} (v : Config ι → ℂ) (m : Config ι) (hw : 0 ≤ w m) :
    ‖weight w v m‖ = w m*‖v m‖ := by
  rw [weight,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw]

def outside (i j : ι) (R : ℝ) (v : Config ι → ℂ) (m : Config ι) :=
  if R/2 ≤ (m i:ℝ) ∨ R/2 ≤ (m j:ℝ) then v m else 0

theorem load_left (M : ℕ) {m : Config ι} (h : m j ≤ m i) :
    load M i j m ≤ ((M:ℝ)+3)*(m i+1:ℝ) := by
  have hj : (m j:ℝ) ≤ m i := by exact_mod_cast h
  unfold load
  nlinarith [Nat.cast_nonneg (α:=ℝ) (m i),show 0 ≤ (M:ℝ)*(m i) by positivity]

theorem outside_cost (M : ℕ) (i j : ι) (R : ℝ) (v : Config ι → ℂ) (m : Config ι) :
    ‖weight (load M i j) (outside i j R v) m‖ ≤
      ((M:ℝ)+3)*(tail i R v m+tail j R v m) := by
  rw [weight_norm _ _ (load_pos _ _ _ _).le,outside]
  split
  next h =>
    rcases le_total (m j) (m i) with hij|hji
    · have hi : R/2 ≤ (m i:ℝ) := h.elim id (fun hh => hh.trans (by exact_mod_cast hij))
      apply le_trans _ (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (tail_pos j R v m)) (by positivity : 0 ≤ (M:ℝ)+3))
      rw [tail,ite_eq_left hi,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (load_left M hij) (norm_nonneg _)
    have hj : R/2 ≤ (m j:ℝ) := h.elim (fun hh => hh.trans (by exact_mod_cast hji)) id
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (tail_pos i R v m)) (by positivity : 0 ≤ (M:ℝ)+3))
    rw [tail,ite_eq_left hj,←mul_assoc,load_swap]
    exact mul_le_mul_of_nonneg_right (load_left M hji) (norm_nonneg _)
  rw [norm_zero,mul_zero]
  exact mul_nonneg (by positivity) (add_nonneg (tail_pos _ _ _ _) (tail_pos _ _ _ _))

def pairTail (M : ℕ) (R L : ℝ) (k : ℕ) := ((M:ℝ)+3)*(2*tailNorm R L k)

theorem pairTail_nonneg (M : ℕ) (hR : 0 < R) (L : ℝ) (k : ℕ) :
    0 ≤ pairTail M R L k := by unfold pairTail tailNorm; positivity

/-- A high moment on each site individually controls both occupation
factors in the tail of the pair, even if the occupations are correlated. -/
theorem pair_tail (M : ℕ) (hR : 0 < R)
    (hi : Limited ((create i^(2*k+2)) v) (L^(2*k+2)))
    (hj : Limited ((create j^(2*k+2)) v) (L^(2*k+2))) :
    Limited (weight (load M i j) (outside i j R v)) (pairTail M R L k) := by
  have ht : 0 ≤ tailNorm R L k := by unfold tailNorm; positivity
  have hh := ((tail_limited hR hi).add (tail_limited hR hj) ht ht).scale (Complex.ofReal ((M:ℝ)+3))
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),←two_mul] at hh
  apply hh.dominate
  intro m
  rw [Pi.smul_apply,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),
    Pi.add_apply,←Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg (tail_pos _ _ _ _) (tail_pos _ _ _ _))]
  exact outside_cost _ _ _ _ _ _

end HP
end Spin
end Squeezing.WaveQuantum
