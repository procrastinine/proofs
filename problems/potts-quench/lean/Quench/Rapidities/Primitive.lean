module

public import Quench.Rapidities.Piecewise
public import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Centred tests of the fractional part
-/

@[expose] public section
noncomputable section

open Finset Filter Set Topology Real MeasureTheory
namespace Quench.Bethe

variable {n : ℕ} {c x y a b m : ℝ} {u : Fin n → ℝ} {z ξ K R : ℝ → ℝ}

/-- A test `p` with primitive `P` returning to its starting value at each jump.
Both bounds fix a common normalization for the error estimate. -/
structure Centred (P p : ℝ → ℝ) : Prop where
  derivative : ∀ t, HasDerivAt P (p t) t
  jump : P (1/2) = P (-(1/2))
  continuous : Continuous p
  bound : ∀ t, |t| ≤ 1/2 → ‖p t‖ ≤ 1
  primitive : ∀ t, |t| ≤ 1/2 → ‖P t‖ ≤ 1

theorem centred_first : Centred (fun t => t^2/2) (fun t => t) where
  derivative t := by
    convert ((hasDerivAt_id' t).pow 2).div_const 2 using 1
    ring
  jump := by norm_num
  continuous := continuous_id
  bound t ht := by rw [norm_eq_abs];linarith
  primitive t ht := by
    rw [norm_eq_abs,abs_div,abs_pow]
    norm_num
    nlinarith [abs_nonneg t,sq_abs t]

theorem centred_second : Centred (fun t => t^3/3 - t/12) (fun t => t^2 - 1/12) where
  derivative t := by
    convert (((hasDerivAt_id' t).pow 3).div_const 3).sub
      ((hasDerivAt_id' t).div_const 12) using 1
    ring
  jump := by norm_num
  continuous := by fun_prop
  bound t ht := by
    rw [norm_eq_abs,abs_le]
    constructor <;> nlinarith [abs_nonneg t,sq_abs t]
  primitive t ht := by
    rw [norm_eq_abs]
    apply (abs_sub _ _).trans
    rw [abs_div,abs_pow,abs_div]
    norm_num
    have h₁ : |t|^2 ≤ (1/2:ℝ)^2 := by gcongr
    nlinarith [mul_le_mul_of_nonneg_right h₁ (abs_nonneg t)]

namespace Centred

variable {P p : ℝ → ℝ} (hp : Centred P p) (h : Filled ξ K R u z c)
variable {f f' : ℝ → ℝ}

include hp

theorem cont : Continuous P := continuous_iff_continuousAt.mpr fun x => (hp.derivative x).continuousAt

include h

theorem measured : Measurable (fun x => p (deviation u z c x)) :=
  hp.continuous.measurable.comp h.measurable_d

theorem norm (x : ℝ) : ‖p (deviation u z c x)‖ ≤ 1 := hp.bound _ (h.bound x)

theorem integral (hf : Integrable f) : Integrable (fun x => f x * p (deviation u z c x)) :=
  hf.mul_bdd (hp.measured h).aestronglyMeasurable (.of_forall (hp.norm h))

theorem product_deriv (hf : HasDerivAt f (f' x) x) (hx : x ∉ Finset.univ.image u) :
    HasDerivAt (fun t => f t * P (deviation u z c t))
      (f' x * P (deviation u z c x) + f x * (deriv z x * p (deviation u z c x))) x := by
  have hz := h.regular (x := x) (by simpa [Set.mem_range] using hx)
  rw [mul_comm (deriv z x)]
  exact hf.fun_mul ((hp.derivative _).comp _ hz)

theorem product_cont (hf : Continuous f) :
    Continuous (fun x => f x * P (deviation u z c x)) :=
  hf.mul (h.continuous_primitive hp.cont hp.jump)

theorem parts (g : CriticalKernel ξ K R m) (hab : a ≤ b) (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : Continuous f') :
    (∫ x in a..b, f' x * P (deviation u z c x)) +
        (∫ x in a..b, f x * (deriv z x * p (deviation u z c x))) =
      f b * P (deviation u z c b) - f a * P (deviation u z c a) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hi := (hf'.mul (h.continuous_primitive hp.cont hp.jump)).intervalIntegrable a b (μ := volume)
  have hj := (hp.integral h (g.phase_integrable h)).intervalIntegrable.continuousOn_mul
    hc.continuousOn (a := a) (b := b)
  change IntervalIntegrable (fun x => f' x * P (deviation u z c x)) volume a b at hi
  rw [← intervalIntegral.integral_add hi hj]
  exact piecewise_integral (Finset.univ.image u) (hp.product_cont h hc) hab (hi.add hj)
    (fun x _ => hp.product_deriv h (hf x))

end Centred

end Quench.Bethe
end
