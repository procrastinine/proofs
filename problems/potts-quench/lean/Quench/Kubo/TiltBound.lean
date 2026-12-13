module

public import Quench.Kubo.AnalyticError

/-!
# A size-independent neighbourhood free of zeros of the tilted partition function
-/

@[expose] public section
noncomputable section

open Finset Filter Topology
namespace Quench.Potts.Kubo

open Matrix NormedSpace Protocol
open scoped Matrix.Norms.Operator
open scoped Classical

variable {I : Type*} [Fintype I] [DecidableEq I]
  {X Y : Matrix I I ℂ} {A B : ℝ} {z w : ℂ}

local notation "V" => EuclideanSpace ℂ I

variable [Nonempty I] {R : ℝ} {D : Matrix I I ℂ}

open Metric

variable {M : ℝ}

def tiltRadius (R M : ℝ) := R / (2*(M+1))

theorem tiltRadius_pos (hR : 0 < R) (hm : 0 < M) : 0 < tiltRadius R M := by
  unfold tiltRadius
  positivity

theorem tiltRadius_le (hR : 0 < R) (hm : 0 < M) : tiltRadius R M ≤ R/2 := by
  exact div_le_div_of_nonneg_left hR.le zero_lt_two (by linarith)

theorem BoundedTilt.denominator (h : BoundedTilt (M*A) X Y R)
    (hX : ‖trace (exp X)‖ = A) (hR : 0 < R) (hm : 0 < M) (ha : 0 < A)
    (hz : ‖z‖ < tiltRadius R M) :
    A/2 ≤ ‖traceMoment X Y z‖ := by
  have hz' := hz.trans_le (tiltRadius_le hR hm)
  have hh := h.change (mul_pos hm ha) (hz'.trans (half_lt_self hR))
  rw [hX] at hh
  have hb : (M*A+A)/R * ‖z‖ ≤ A/2 := by
    refine (mul_le_mul_of_nonneg_left hz.le (by positivity)).trans_eq ?_
    unfold tiltRadius
    field_simp
  have hl := norm_sub_norm_le (trace (exp X)) (traceMoment X Y z)
  rw [norm_sub_rev,hX] at hl
  linarith

theorem BoundedTilt.reading (h : BoundedTilt (M*A) X Y R) (hd : BoundedTilt (M*A) X D R)
    (hX : ‖trace (exp X)‖ = A) (hR : 0 < R) (hm : 0 < M) (ha : 0 < A) :
    DiscBound (tiltedReading X Y D) (tiltRadius R M) (4*M/R) := by
  have hh (z : ℂ) (hz : z ∈ ball (0:ℂ) (tiltRadius R M)) :
      A/2 ≤ ‖traceMoment X Y z‖ :=
    h.denominator hX hR hm ha (by simpa using hz)
  refine ⟨tiltRadius_pos hR hm,?_,?_⟩
  · exact (traceMark_diff _ _ _).differentiableOn.div (traceMoment_diff _ _).differentiableOn
      fun z hz => norm_pos_iff.mp ((half_pos ha).trans_le (hh z hz))
  intro z hz
  have hz' : ‖z‖ ≤ R/2 :=
    (show ‖z‖ < tiltRadius R M by simpa using hz).le.trans (tiltRadius_le hR hm)
  rw [tiltedReading,norm_div]
  rw [div_le_iff₀ ((half_pos ha).trans_le (hh z hz))]
  refine (h.mark hd hR (mul_pos hm ha) hz').trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hh z hz) (by positivity))
  exact le_of_eq (by field_simp;ring)

theorem BoundedTilt.error (h : BoundedTilt (M*A) X Y R) (hd : BoundedTilt (M*A) X D R)
    (hX : ‖trace (exp X)‖ = A) (hR : 0 < R) (hm : 0 < M) (ha : 0 < A)
    {f : ℝ → ℝ} (he : ∀ t : ℝ, (tiltedReading X Y D t).re = f t)
    {t : ℝ} (ht : |t| < tiltRadius R M) (hne : t ≠ 0) :
    |(f t - f 0)/t - deriv f 0| ≤ (16*M/R/tiltRadius R M^2) * |t| := by
  refine ((h.reading hd hX hR hm ha).real_error he ht hne).trans_eq ?_
  ring

end Quench.Potts.Kubo
end
