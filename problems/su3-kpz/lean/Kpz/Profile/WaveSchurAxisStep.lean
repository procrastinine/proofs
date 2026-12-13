module

public import Kpz.Profile.WaveSchurAxis

/-!
# The cumulative mass and its alternating derivative

Write z = exp(t) in the positive real form of the two-coordinate
recursion. The derivative is in the parameter t at fixed side length.
The first two moments involve no second derivatives.
-/

@[expose] public section

noncomputable section

open Real

namespace Kpz.Profile.Schur.Axis

def P (a : ℕ → ℝ) (L c t : ℝ) (n : ℕ) := X a L c n t * Y a L c n t

def G (a : ℕ → ℝ) (L c t : ℝ) (n : ℕ) :=
  (deriv (X a L c n) t * Y a L c n t - X a L c n t * deriv (Y a L c n) t)/2

def H (a : ℕ → ℝ) (L c t : ℝ) (n : ℕ) :=
  deriv (X a L c n) t * deriv (Y a L c n) t

def mass (a : ℕ → ℝ) (L c t : ℝ) : ℕ → ℝ
  | 0 => X a L c 0 t ^ 2
  | n+1 => a (n+1) * (X a L c (n+1) t ^ 2 + V a L c n t ^ 2)

def energy (a : ℕ → ℝ) (L c t : ℝ) : ℕ → ℝ
  | 0 => deriv (X a L c 0) t ^ 2
  | n+1 => a (n+1) * (deriv (X a L c (n+1)) t ^ 2 + deriv (V a L c n) t ^ 2)

variable {b : ℝ → ℕ → ℝ} {L : ℝ} (h : ScalarFlow b) (hL : 0 ≤ L) (c t : ℝ)

lemma derivative_Y (a : ℕ → ℝ) (L c t : ℝ) (n : ℕ) :
    HasDerivAt (Y a L c n) (Y a L c n t + exp t * deriv (V a L c n) t) t :=
  (Real.hasDerivAt_exp t).mul ((differentiable a L c n).2 t).hasDerivAt

include h hL

lemma first (n : ℕ) :
    radius (b L) n * X (b L) L c (n+1) t =
    exp t * X (b L) L c n t + b L (n+1)*V (b L) L c n t := by
  have he := h.upper hL c (exp t) n
  rw [(cast_pair _ _ _ t n).1,(cast_pair _ _ _ t n).2,(cast_pair _ _ _ t (n+1)).1] at he
  norm_cast at he
  linarith only [he]

lemma second (n : ℕ) :
    Y (b L) L c (n+1) t =
    b L (n+1)*X (b L) L c (n+1) t + radius (b L) n * V (b L) L c n t := by
  have he := h.lower hL c (z:=(exp t:ℂ)) (by exact_mod_cast (exp_pos t).ne') n
  rw [(cast_pair _ _ _ t (n+1)).1,(cast_pair _ _ _ t (n+1)).2,(cast_pair _ _ _ t n).2] at he
  norm_cast at he

lemma first_deriv (n : ℕ) :
    radius (b L) n * deriv (X (b L) L c (n+1)) t =
    exp t * (X (b L) L c n t + deriv (X (b L) L c n) t) +
      b L (n+1)*deriv (V (b L) L c n) t := by
  have hx := ((differentiable (b L) L c (n+1)).1 t).hasDerivAt.const_mul (radius (b L) n)
  have hy := ((Real.hasDerivAt_exp t).mul ((differentiable (b L) L c n).1 t).hasDerivAt).add
    (((differentiable (b L) L c n).2 t).hasDerivAt.const_mul (b L (n+1)))
  rw [show (fun x => radius (b L) n * X (b L) L c (n+1) x) =
    (fun x => exp x * X (b L) L c n x + b L (n+1)*V (b L) L c n x) from
    funext (fun x => first h hL c x n)] at hx
  rw [mul_add]
  exact hx.unique hy

lemma second_deriv (n : ℕ) :
    deriv (Y (b L) L c (n+1)) t =
    b L (n+1)*deriv (X (b L) L c (n+1)) t + radius (b L) n * deriv (V (b L) L c n) t := by
  have hx := (((differentiable (b L) L c (n+1)).1 t).hasDerivAt.const_mul
    (b L (n+1))).add (((differentiable (b L) L c n).2 t).hasDerivAt.const_mul (radius (b L) n))
  rw [show Y (b L) L c (n+1) =
    (fun x => b L (n+1)*X (b L) L c (n+1) x + radius (b L) n*V (b L) L c n x) from
    funext (fun x => second h hL c x n)]
  exact hx.deriv

end Kpz.Profile.Schur.Axis
