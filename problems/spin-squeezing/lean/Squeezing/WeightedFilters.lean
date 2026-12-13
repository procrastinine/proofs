module

public import Squeezing.WeightedTest

@[expose] public section

/-!
# Resolvent filters and two telescoping scalar inequalities
-/

noncomputable section
namespace Squeezing.WeightedTorque
open ChainOperators Conjecture GuardHilbert HybridGibbs Mixed MixedNoise
open GraphEnergy GraphEnergy.Thermal GraphEnergy.MeanField ProductEnergy
open Velocity Velocity.Pointer TowerIdentity
open Ward hiding ad
open scoped InnerProductSpace
variable {N : ℕ} {σ L R A B G T D : Op N} {x s t b z C K : ℝ}


def even (s x : ℝ) := s^2 / (s^2+x^2)
def odd (s x : ℝ) := s*x / (s^2+x^2)
def high (s x : ℝ) := 1 - even s x
def mass (s x : ℝ) := 2*s*high s x
def response (s x : ℝ) := s*x*((high s x+odd s x)^2-(high s x-odd s x)^2)
def envelope (s x : ℝ) := s * |x| / (s+|x|)
def lower (s x : ℝ) := x^2 * even s x

theorem high_eq (hs : 0 < s) (x : ℝ) : high s x = x^2 / (s^2+x^2) := by
  unfold high even
  field_simp
  ring

theorem even_unit (hs : 0 < s) (x : ℝ) :
    0 ≤ even s x ∧ even s x ≤ 1 := by
  unfold even
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (le_add_of_nonneg_right (sq_nonneg _))⟩

theorem odd_unit (hs : 0 < s) (x : ℝ) : |odd s x| ≤ 1 := by
  rw [odd,abs_div,abs_of_pos (by positivity : 0 < s^2+x^2),div_le_one (by positivity)]
  exact abs_le.mpr ⟨by nlinarith only [sq_nonneg (s+x),sq_nonneg x,sq_nonneg s],
    by nlinarith only [sq_nonneg (s-x),sq_nonneg x,sq_nonneg s]⟩

theorem high_unit (hs : 0 < s) (x : ℝ) : 0 ≤ high s x ∧ high s x ≤ 1 :=
  ⟨sub_nonneg.mpr (even_unit hs x).2,sub_le_self _ (even_unit hs x).1⟩

theorem scaled_even (hs : 0 < s) (x : ℝ) :
    x * even s x = s * odd s x ∧ x * odd s x = s * high s x := by
  rw [high_eq hs]
  unfold even odd
  constructor <;> ring

theorem circles (hs : 0 < s) (x : ℝ) :
    (high s x + odd s x)^2 + (high s x - odd s x)^2 = 2*high s x := by
  rw [high_eq hs,odd]
  field_simp
  ring

theorem mass_step (hs : 0 < s) (x : ℝ) :
    mass s x ≤ 8 * (envelope (2*s) x - envelope s x) := by
  have he : envelope (2*s) x - envelope s x =
      s*x^2 / ((2*s+|x|)*(s+|x|)) := by
    unfold envelope
    field_simp
    nlinarith only [sq_abs x]
  rw [mass,high_eq hs,he,←mul_div_assoc,←mul_div_assoc]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hh : 2*((2*s+|x|)*(s+|x|)) ≤ 8*(s^2+x^2) := by
    nlinarith only [sq_abs x,sq_nonneg (s-|x|),sq_nonneg x,sq_nonneg s]
  linarith only [mul_le_mul_of_nonneg_right hh (show 0 ≤ s*x^2 by positivity)]

theorem response_step (hs : 0 < s) (x : ℝ) :
    lower (2*s) x - lower s x ≤ response s x := by
  rw [response,high_eq hs,odd,lower,lower,even,even]
  field_simp
  nlinarith only [show 0 ≤ s^3*x^4 by positivity,show 0 ≤ s*x^6 by positivity]

theorem envelope_bound (hs : 0 < s) (x : ℝ) : envelope s x ≤ |x| := by
  rw [envelope,div_le_iff₀ (by positivity)]
  nlinarith only [sq_nonneg |x|]

theorem lower_start (hs : 0 < s) (x : ℝ) : lower s x ≤ s^2 := by
  rw [lower,even,←mul_div_assoc,div_le_iff₀ (by positivity)]
  nlinarith only [sq_nonneg (s^2)]

theorem lower_end (hs : 0 < s) (hx : |x| ≤ s) : x^2/2 ≤ lower s x := by
  rw [lower,even,←mul_div_assoc,le_div_iff₀ (by positivity)]
  have hh := pow_le_pow_left₀ (abs_nonneg x) hx 2
  rw [sq_abs] at hh
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg x)]

end Squeezing.WeightedTorque
