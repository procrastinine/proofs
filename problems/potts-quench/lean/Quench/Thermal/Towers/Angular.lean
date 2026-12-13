module

public import Quench.Thermal.Towers.WindowLimit

/-!
# Sine and cosine tests of the spacelike commutator

In coordinates centered at π, each chiral plane wave contributes a
sign from its integer level. The imaginary part of a product of waves
of opposite frequency is a difference of two real products. Even
cutoffs preserve the separation into sine and cosine terms.
-/

@[expose] public section
noncomputable section

open Filter Set Topology Real

namespace Quench.Tower

open MeasureTheory intervalIntegral
open scoped ContDiff

def sineTest (n : ℕ) (a x : ℝ) := window n x * (2*sin (a*x))
def cosineTest (n : ℕ) (a x : ℝ) := window n x * (2*cos (a*x))

def sine (f : ℝ → ℝ) (l : ℝ) (i : ℕ) :=
  (-1:ℝ)^i * ((∫ x in -π..π, f x * sin ((i+l)*x)) / (2*π))
def cosine (f : ℝ → ℝ) (l : ℝ) (i : ℕ) :=
  (-1:ℝ)^i * ((∫ x in -π..π, f x * cos ((i+l)*x)) / (2*π))

def commutator (l : ℝ) (f g : ℝ → ℝ) (i j : ℕ) :=
  sine f l i * cosine g l j - cosine f l i * sine g l j

theorem sineTest_interior (n : ℕ) (a : ℝ) : Interior (sineTest n a) := by
  refine ⟨(window_inside n).smooth.mul (by fun_prop :
    ContDiff ℝ ∞ (fun x => 2*sin (a*x))),?_⟩
  exact tsupport_mul_subset_left.trans (window_inside n).inside

theorem cosineTest_interior (n : ℕ) (a : ℝ) : Interior (cosineTest n a) := by
  refine ⟨(window_inside n).smooth.mul (by fun_prop :
    ContDiff ℝ ∞ (fun x => 2*cos (a*x))),?_⟩
  exact tsupport_mul_subset_left.trans (window_inside n).inside

theorem cosine_sineTest (n : ℕ) (a l : ℝ) (i : ℕ) : cosine (sineTest n a) l i = 0 := by
  rw [cosine,odd_zero,zero_div,mul_zero]
  intro x
  simp only [sineTest,window_even,mul_neg,sin_neg,cos_neg,neg_mul]

theorem sine_cosineTest (n : ℕ) (a l : ℝ) (i : ℕ) : sine (cosineTest n a) l i = 0 := by
  rw [sine,odd_zero,zero_div,mul_zero]
  intro x
  simp only [cosineTest,window_even,mul_neg,sin_neg,cos_neg]

theorem window_cos_int (n : ℕ) (a : ℝ) :
    IntervalIntegrable (fun x => window n x * cos (a*x)) volume (-π) π :=
  ((window_continuous n).mul (continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable _ _

theorem sine_sineTest (n : ℕ) (a l : ℝ) :
    sine (sineTest n a) l = read (shiftedWave n a) l (-1) := by
  funext i
  have he (x : ℝ) : sineTest n a x * sin ((i+l)*x) =
      window n x * cos ((a-((i:ℝ)+l))*x) - window n x * cos ((a+((i:ℝ)+l))*x) := by
    rw [sineTest,mul_assoc,two_mul_sin_mul_sin,sub_mul,add_mul a,mul_sub]
  simp only [sine,he]
  rw [intervalIntegral.integral_sub (window_cos_int _ _) (window_cos_int _ _),
    even_cosine,even_cosine,read,plus,minus,shiftedWave,shiftedWave,← sub_eq_add_neg]
  have hp := pi_pos
  field_simp
  ring

theorem cosine_cosineTest (n : ℕ) (a l : ℝ) :
    cosine (cosineTest n a) l = read (shiftedWave n a) l 1 := by
  funext i
  have he (x : ℝ) : cosineTest n a x * cos ((i+l)*x) =
      window n x * cos ((a-((i:ℝ)+l))*x) + window n x * cos ((a+((i:ℝ)+l))*x) := by
    rw [cosineTest,mul_assoc,two_mul_cos_mul_cos,sub_mul,add_mul a,mul_add]
  simp only [cosine,he]
  rw [intervalIntegral.integral_add (window_cos_int _ _) (window_cos_int _ _),
    even_cosine,even_cosine,read,plus,minus,shiftedWave,shiftedWave,← sub_eq_add_neg]
  have hp := pi_pos
  field_simp

theorem commutator_eq (l a b : ℝ) (n m : ℕ) :
    commutator l (sineTest n a) (cosineTest m b) =
      tensor (read (shiftedWave n a) l (-1)) (read (shiftedWave m b) l 1) := by
  funext i j
  rw [commutator,sine_sineTest,cosine_cosineTest,cosine_sineTest,zero_mul,sub_zero]
  rfl

end Quench.Tower
end
