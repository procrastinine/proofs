module

public import Kpz.Profile.WaveSchurAxisStep

/-!
# A finite variance identity for Schur transfers

At any truncation the squared derivative of the two real coordinates
sums to a variance with one boundary correction. The correction is a
square and is expressed entirely in terms of the cumulative mass.
-/

@[expose] public section

noncomputable section

open Real Finset

namespace Kpz.Profile.Schur.Axis

variable {b : ℝ → ℕ → ℝ} {L : ℝ} (h : ScalarFlow b) (hL : 0 ≤ L) (c t : ℝ)

include h hL in
theorem P_succ (n : ℕ) :
    P (b L) L c t (n+1) = P (b L) L c t n + mass (b L) L c t (n+1) := by
  unfold P
  rw [mass, second h hL, Y]
  linear_combination V (b L) L c n t * first h hL c t n

include h hL in
theorem G_succ (n : ℕ) :
    G (b L) L c t (n+1) = G (b L) L c t n + P (b L) L c t n := by
  unfold G P
  rw [second h hL, second_deriv h hL, (derivative_Y _ _ _ _ n).deriv, Y]
  linear_combination (V (b L) L c n t / 2) * first_deriv h hL c t n -
    (deriv (V (b L) L c n) t / 2) * first h hL c t n

include h hL in
theorem H_succ (n : ℕ) :
    H (b L) L c t (n+1) = H (b L) L c t n + energy (b L) L c t (n+1) -
      2 * G (b L) L c t n - P (b L) L c t n := by
  unfold H G P
  rw [energy, second_deriv h hL, (derivative_Y _ _ _ _ n).deriv, Y]
  linear_combination deriv (V (b L) L c n) t * first_deriv h hL c t n

/-- Truncated raw moments of the integer distribution. -/
def moment (a : ℕ → ℝ) (L c t : ℝ) (k n : ℕ) : ℝ :=
  ∑ i ∈ range (n+1), (i:ℝ)^k * mass a L c t i

/-- Squared speeds of the real kernel coordinates up to index n. -/
def speed (a : ℕ → ℝ) (L c t : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range (n+1), energy a L c t i

include h hL

theorem cumulative (n : ℕ) :
    (∑ i ∈ range (n+1), mass (b L) L c t i) = P (b L) L c t n := by
  induction n with
  | zero => simp [mass,P,initial_Y,pow_two]
  | succ n ih => rw [sum_range_succ, ih, P_succ h hL]

theorem mean (n : ℕ) :
    G (b L) L c t n = n * P (b L) L c t n - moment (b L) L c t 1 n := by
  induction n with
  | zero => simp [G,moment,initial_Y]; ring
  | succ n ih =>
    rw [G_succ h hL,ih,P_succ h hL]
    unfold moment
    rw [sum_range_succ _ (n+1)]
    push_cast
    ring

theorem squares (n : ℕ) :
    speed (b L) L c t n - H (b L) L c t n = (n:ℝ)^2 * P (b L) L c t n -
      2*n * moment (b L) L c t 1 n + moment (b L) L c t 2 n := by
  induction n with
  | zero => simp [speed,energy,H,initial_Y,pow_two,moment]
  | succ n ih =>
    rw [H_succ h hL,mean h hL,P_succ h hL]
    unfold speed moment at *
    rw [sum_range_succ _ (n+1),sum_range_succ _ (n+1),sum_range_succ _ (n+1)]
    push_cast
    linear_combination ih

omit h hL in
lemma deriv_P (a : ℕ → ℝ) (L c t : ℝ) (n : ℕ) :
    HasDerivAt (fun u => P a L c u n)
      (deriv (X a L c n) t * Y a L c n t + X a L c n t * deriv (Y a L c n) t) t :=
  ((differentiable a L c n).1 t).hasDerivAt.mul
    (derivative_Y a L c t n).differentiableAt.hasDerivAt

theorem variance (n : ℕ) :
    P (b L) L c t n * speed (b L) L c t n =
    P (b L) L c t n * moment (b L) L c t 2 n - (moment (b L) L c t 1 n)^2 +
      (deriv (fun u => P (b L) L c u n) t)^2/4 := by
  have h₁ := mean h hL c t n
  have h₂ := squares h hL c t n
  rw [(deriv_P _ _ _ _ n).deriv]
  have he : (deriv (X (b L) L c n) t * Y (b L) L c n t +
      X (b L) L c n t * deriv (Y (b L) L c n) t)^2/4 =
      P (b L) L c t n * H (b L) L c t n + (G (b L) L c t n)^2 := by unfold P H G; ring
  rw [he,h₁]
  linear_combination P (b L) L c t n * h₂

end Kpz.Profile.Schur.Axis
