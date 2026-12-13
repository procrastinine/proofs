module

public import Kpz.Profile.WaveSchurVariance

/-!
# Differentiating the spectral parameter by the discrete Painlevé equation

For the two coordinates at index n there is a closed formula for
their derivatives. It involves only the adjacent Schur coefficients.
In particular one can pass to the limit in the finite moment identities
using the factorial bound alone.
-/

@[expose] public section

noncomputable section

open Real

namespace Kpz.Profile.Schur.Axis

/-- The first row of the differential equation in the spectral parameter.
The second row is its negative with the two variables interchanged. -/
def row (L k a b z w x y : ℝ) :=
  (k - L*(z^2+w^2) + 2*L*a*b)*x + 2*L*(a*w^2-b)*y

private lemma transport {L k a b c z w : ℝ} (x y : ℝ) (hz : z*w = 1)
    (hp : (k+1)*b = L*(1-b^2)*(a+c)) :
    row L (k+1) b c z w (z*x + b*w*y) (b*z*x + w*y) =
      z*(x + row L k a b z w x y) - b*w*(row L k a b w z y x + y) := by
  unfold row
  linear_combination 2*L*(b*(a*z+b*w)*x - (b*z+a*w)*y) * hz + 2*w*y * hp

private lemma scale (L k a b z w x y r : ℝ) :
    r * row L k a b z w x y = row L k a b z w (r*x) (r*y) := by
  unfold row
  ring

private lemma start (L c t : ℝ) :
    HasDerivAt (fun u => c * exp (-L * ((exp u)^2 + (exp u)⁻¹^2) / 2))
      (-L * ((exp t)^2 - (exp t)⁻¹^2) * (c * exp (-L * ((exp t)^2 + (exp t)⁻¹^2) / 2))) t := by
  have he := Real.hasDerivAt_exp t
  have hi : HasDerivAt (fun u => (exp u)⁻¹) (-(exp t)⁻¹) t := by
    refine (he.inv (exp_pos t).ne').congr_deriv ?_
    have ht := exp_pos t
    field_simp
  refine (((((he.pow 2).add (hi.pow 2)).const_mul (-L)).div_const 2).exp.const_mul c).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub,pow_one,Pi.add_apply,Pi.pow_apply]
  ring

variable {b : ℝ → ℕ → ℝ} {L : ℝ} (h : ScalarFlow b) (hL : 0 ≤ L) (c t : ℝ)

include h hL

lemma transfer (n : ℕ) :
    radius (b L) n * X (b L) L c (n+1) t =
      exp t * X (b L) L c n t + b L (n+1) * (exp t)⁻¹ * Y (b L) L c n t ∧
    radius (b L) n * Y (b L) L c (n+1) t =
      b L (n+1) * exp t * X (b L) L c n t + (exp t)⁻¹ * Y (b L) L c n t := by
  have hr : radius (b L) n ^ 2 = 1-b L (n+1)^2 := sq_sqrt (h.factor hL _).1
  have he : (exp t)⁻¹ * Y (b L) L c n t = V (b L) L c n t :=
    inv_mul_cancel_left₀ (exp_pos t).ne' _
  rw [second h hL, mul_assoc (b L (n+1)) (exp t)⁻¹, he]
  constructor
  · exact first h hL c t n
  linear_combination b L (n+1) * first h hL c t n + V (b L) L c n t * hr

theorem spectral (n : ℕ) :
    deriv (X (b L) L c n) t =
      row L n (b L n) (b L (n+1)) (exp t) (exp t)⁻¹ (X (b L) L c n t) (Y (b L) L c n t) ∧
    deriv (Y (b L) L c n) t =
      -row L n (b L n) (b L (n+1)) (exp t)⁻¹ (exp t) (Y (b L) L c n t) (X (b L) L c n t) := by
  induction n with
  | zero =>
    rw [initial_Y, funext (initial_X (b L) L c), (start L c t).deriv,h.boundary L hL]
    unfold row
    push_cast
    constructor <;> ring
  | succ n ih =>
    have hp : ((n:ℝ)+1)*b L (n+1) = L*(1-b L (n+1)^2)*(b L n+b L (n+2)) := by
      simpa using h.painleve hL (n+1)
    have hs := transfer h hL c t n
    have hv : deriv (V (b L) L c n) t =
        (exp t)⁻¹ * (deriv (Y (b L) L c n) t - Y (b L) L c n t) := by
      rw [(derivative_Y _ _ _ _ n).deriv,add_sub_cancel_left,
        inv_mul_cancel_left₀ (exp_pos t).ne']
    have hm := (h.radius_pos hL n).ne'
    push_cast
    constructor
    · apply mul_left_cancel₀ hm
      rw [scale,hs.1,hs.2,transport _ _ (mul_inv_cancel₀ (exp_pos t).ne') hp,
        first_deriv h hL,hv,ih.1,ih.2]
      ring
    · apply mul_left_cancel₀ hm
      rw [mul_neg,scale,hs.1,hs.2,add_comm (_ * _ * X _ _ _ n t) _]
      rw [add_comm (exp t * X _ _ _ n t),transport _ _ (inv_mul_cancel₀ (exp_pos t).ne') hp,
        second_deriv h hL]
      have he := first_deriv h hL c t n
      rw [hv,ih.1,ih.2] at he
      have hr : radius (b L) n ^ 2 = 1-b L (n+1)^2 := sq_sqrt (h.factor hL _).1
      rw [hv,ih.2]
      linear_combination b L (n+1) * he +
        ((exp t)⁻¹ * (-row L n (b L n) (b L (n+1)) (exp t)⁻¹ (exp t)
          (Y (b L) L c n t) (X (b L) L c n t) - Y (b L) L c n t)) * hr

end Kpz.Profile.Schur.Axis
